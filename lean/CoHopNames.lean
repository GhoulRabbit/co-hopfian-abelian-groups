import CoHopAllPrimes
import CoHopCriterion
/-!
A common naming set. The discrepancy between a vector and its chosen
lift has genuinely finite support. We verify this before passing to a
single numbering by the naturals, shared by all trees.
-/
noncomputable section
open Filter
namespace CoHopf

abbrev Polys := {q : Vec // Bounded q}

instance countPolys : Countable Polys := by
  have h (q : Polys) : (Function.support q.val).Finite := by
    obtain ⟨m,hm⟩ := q.property
    exact (Set.finite_Iio m).subset (fun n hn => lt_of_not_ge fun he => hn (hm n he))
  let f : Polys → (ℕ →₀ RingP) := fun q => Finsupp.ofSupportFinite q.val (h q)
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    simpa [f,Finsupp.ofSupportFinite_coe] using congrArg (fun t : ℕ →₀ RingP => (t : Vec)) he
  exact hi.countable

instance infPolys : Infinite Polys := by
  let f : ℕ → Polys := fun n => ⟨spike n 1,spike_bdd _ _⟩
  apply Infinite.of_injective f
  intro m n he
  by_contra h
  have t := congrArg (fun q : Polys => q.val m) he
  simp [f,spike,h] at t

namespace Samples
variable (s : Samples)

def FinitePart (d : s.Space) : Prop :=
  s.Short d ∧ ∀ b : Block, ∀ᶠ k in atTop, d (b,k) = 0

abbrev D := {d : s.Space // s.FinitePart d}

theorem support_finite {d : s.Space} (h : s.FinitePart d) :
    {i : Idx | d i ≠ 0}.Finite := by
  obtain ⟨⟨m,hm⟩,he⟩ := h
  have hB := (Set.finite_Iio m).prod (Set.finite_univ (α := Bool))
  let S := fun b : Block => {i : Idx | i.1 = b ∧ d i ≠ 0}
  have hs (b : Block) : (S b).Finite := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (he b)
    apply ((Set.finite_singleton b).prod (Set.finite_Iio n)).subset
    rintro ⟨b',k⟩ ⟨(hb : b' = b),hk⟩
    subst b'
    exact ⟨rfl,lt_of_not_ge fun h' => hk (hn k h')⟩
  apply (hB.biUnion (t := S) (fun b _ => hs b)).subset
  intro i hi
  exact Set.mem_biUnion ⟨lt_of_not_ge (fun h' => hi (hm i h')),Set.mem_univ _⟩ ⟨rfl,hi⟩

instance countD : Countable s.D := by
  let v : s.D → Idx → ℕ := fun d i => (d.val i).val
  have h (d : s.D) : (Function.support (v d)).Finite := by
    apply (s.support_finite d.property).subset
    intro i hi he
    exact hi (by simp [v,he])
  let f : s.D → (Idx →₀ ℕ) := fun d => Finsupp.ofSupportFinite (v d) (h d)
  have hi : Function.Injective f := by
    intro a b he
    have e : v a = v b := by
      simpa [f,Finsupp.ofSupportFinite_coe] using congrArg (fun t : Idx →₀ ℕ => (t : Idx → ℕ)) he
    apply Subtype.ext
    funext i
    have t : (a.val i).val = (b.val i).val := congrFun e i
    exact ZMod.val_injective (s.p i) t
  exact hi.countable

instance dz : Nonempty s.D := ⟨⟨0, ⟨0,fun _ _ => rfl⟩, fun _ => Eventually.of_forall fun _ => rfl⟩⟩

abbrev Names := s.D × Polys

def idx : ℕ ≃ s.Names := (numbering s.Names).symm

def name (F : Link) (x : s.Names) : s.Space := x.1.val + s.lift F x.2.val

theorem name_tells (F : Link) (x : s.Names) : s.Tells F (s.name F x) x.2.val := by
  obtain ⟨⟨m,hm⟩,hd⟩ := x.1.property
  obtain ⟨hq,⟨n,hn⟩,hl⟩ := s.lift_tells F x.2.val x.2.property
  refine ⟨hq, ⟨max m n,fun i hi => ?_⟩, ?_⟩
  · simp [name,hm i (by omega),hn i (by omega)]
  · intro b
    filter_upwards [hd b,hl b] with k hk he
    rw [name,Pi.add_apply,hk,zero_add,he]

def named (F : Link) (x : s.Names) : s.group F := ⟨s.name F x,_,s.name_tells F x⟩

theorem residue {F : Link} {x : s.Space} {q : Vec} (hx : s.Tells F x q) :
    s.FinitePart (x-s.lift F q) := by
  obtain ⟨hq,⟨m,hm⟩,hd⟩ := hx
  obtain ⟨_,⟨n,hn⟩,hl⟩ := s.lift_tells F q hq
  refine ⟨⟨max m n,fun i hi => ?_⟩,?_⟩
  · simp [hm i (by omega),hn i (by omega)]
  · intro b
    filter_upwards [hd b,hl b] with k hk he
    rw [Pi.sub_apply,hk,he,sub_self]

theorem named_bij (F : Link) : Function.Bijective (s.named F) := by
  constructor
  · intro x y he
    have hv : s.name F x = s.name F y := congrArg Subtype.val he
    have hx := (s.name_tells F x).2.2
    rw [hv] at hx
    have hq := s.unique hx (s.name_tells F y).2.2
    unfold name at hv
    rw [hq] at hv
    exact Prod.ext (Subtype.ext (add_right_cancel hv)) (Subtype.ext hq)
  · intro x
    obtain ⟨q,hq⟩ := x.property
    refine ⟨(⟨_,s.residue hq⟩,⟨q,hq.1⟩),Subtype.ext ?_⟩
    exact sub_add_cancel x.val (s.lift F q)

def codes (F : Link) : ℕ ≃ s.group F := s.idx.trans (Equiv.ofBijective (s.named F) (s.named_bij F))
end Samples
end CoHopf

#print axioms CoHopf.Samples.support_finite
#print axioms CoHopf.Samples.name_tells
#print axioms CoHopf.Samples.residue
#print axioms CoHopf.Samples.named_bij
