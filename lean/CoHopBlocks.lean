import CoHopTree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Filter.AtTopBot.Basic
/-!
Every level uses two infinite blocks. A sample map is allowed finitely
many exceptions on each fixed sum, product or nonvanishing test. Exact
additivity is recovered in the subgroup by allowing finite discrepancies.
-/
noncomputable section
open Filter MvPolynomial
namespace CoHopf
abbrev Block := ℕ × Bool
abbrev Idx := Block × ℕ
abbrev Vec := ℕ → RingP
abbrev Link := ℕ → RingP →ₐ[ℚ] RingP

structure Samples where
  p : Idx → ℕ
  prime : ∀ i, Nat.Prime (p i)
  inj : Function.Injective p
  get : RingP → (i : Idx) → ZMod (p i)
  zero : ∀ i, get 0 i = 0
  one : ∀ i, get 1 i = 1
  sub : ∀ (b : Block) (x y : RingP), ∀ᶠ k in atTop,
    get (x-y) (b,k) = get x (b,k) - get y (b,k)
  mul : ∀ (b : Block) (x y : RingP), ∀ᶠ k in atTop,
    get (x*y) (b,k) = get x (b,k) * get y (b,k)
  nz : ∀ (b : Block) (x : RingP), x ≠ 0 → ∀ᶠ k in atTop, get x (b,k) ≠ 0

namespace Samples
variable (s : Samples)

instance primeAt (i : Idx) : Fact (s.p i).Prime := ⟨s.prime i⟩
abbrev Space := (i : Idx) → ZMod (s.p i)

theorem detects (b : Block) {x y : RingP}
    (h : ∀ᶠ k in atTop, s.get x (b,k) = s.get y (b,k)) : x = y := by
  by_contra he
  obtain ⟨k,hk,hs,hn⟩ := (h.and ((s.sub b x y).and (s.nz b _ (sub_ne_zero.mpr he)))).exists
  exact hn (by rw [hs,hk,sub_self])

theorem nat (b : Block) (m : ℕ) :
    ∀ᶠ k in atTop, s.get (m : RingP) (b,k) = (m : ZMod (s.p (b,k))) := by
  induction m with
  | zero => simp [s.zero]
  | succ m ih =>
    filter_upwards [ih, s.sub b ((m:RingP)+1) 1] with k hk h
    rw [add_sub_cancel_right, s.one, hk] at h
    rw [Nat.cast_succ, Nat.cast_succ, eq_add_of_sub_eq h.symm]

end Samples

def Bounded (q : Vec) : Prop := ∃ n : ℕ, ∀ j ≥ n, q j = 0

def read (F : Link) (q : Vec) (b : Block) : RingP :=
  if b.2 then q b.1 + F b.1 (q (b.1+1)) else q b.1

@[simp] theorem readA (F : Link) (q : Vec) (n : ℕ) :
    read F q (n,false) = q n := rfl

@[simp] theorem readB (F : Link) (q : Vec) (n : ℕ) :
    read F q (n,true) = q n + F n (q (n+1)) := rfl

theorem read_sub (F : Link) (q t : Vec) (b : Block) :
    read F (q-t) b = read F q b - read F t b := by
  rcases b with ⟨n,a⟩
  cases a
  · rfl
  · simp only [readB, Pi.sub_apply, map_sub]
    exact sub_add_sub_comm _ _ _ _

theorem read_zero (F : Link) (q : Vec) (b : Block)
    (h : q b.1 = 0) (h' : q (b.1+1) = 0) : read F q b = 0 := by
  simp [read,h,h']

def spike (n : ℕ) (a : RingP) : Vec := fun m => if m = n then a else 0

theorem spike_bdd (n : ℕ) (a : RingP) : Bounded (spike n a) :=
  ⟨n+1,fun m hm => if_neg (by omega)⟩

theorem bounded_mul (r : Vec) {q : Vec} (h : Bounded q) : Bounded (r*q) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n, fun m hm => by simp [hn m hm]⟩

theorem read_mul {F : Link} {r : Vec} (h : Compatible F r) (q : Vec) (b : Block) :
    read F (r*q) b = r b.1 * read F q b := by
  rcases b with ⟨n,a⟩
  cases a
  · rfl
  · simp [map_mul, h n, mul_add]

theorem scalar_compat (F : Link) (a : ℚ) : Compatible F (fun _ => C a) := by
  intro n
  exact (F n).commutes a

namespace Samples
variable (s : Samples)

def Short (x : s.Space) : Prop :=
  ∃ n : ℕ, ∀ (i : Idx), i.1.1 ≥ n → x i = 0

def Reads (F : Link) (x : s.Space) (q : Vec) : Prop :=
  ∀ b : Block, ∀ᶠ k in atTop, x (b,k) = s.get (read F q b) (b,k)

def Tells (F : Link) (x : s.Space) (q : Vec) : Prop := Bounded q ∧ s.Short x ∧ s.Reads F x q

theorem unique {F : Link} {x : s.Space} {q r : Vec}
    (h : s.Reads F x q) (g : s.Reads F x r) : q = r := by
  funext n
  apply s.detects (n,false)
  filter_upwards [h (n,false),g (n,false)] with k hk gk using hk.symm.trans gk

def group (F : Link) : AddSubgroup s.Space where
  carrier := {x | ∃ q, s.Tells F x q}
  zero_mem' := by
    refine ⟨0, ⟨0,fun _ _ => rfl⟩, ⟨0,fun _ _ => rfl⟩, ?_⟩
    intro b
    exact Eventually.of_forall fun k => by rw [read_zero F 0 b rfl rfl, s.zero]; rfl
  add_mem' := by
    rintro x y ⟨q,⟨n,hq⟩,⟨m,hx⟩,H⟩ ⟨r,⟨a,hr⟩,⟨b,hy⟩,K⟩
    refine ⟨q+r, ⟨max n a,fun j hj => ?_⟩, ⟨max m b,fun i hi => ?_⟩, ?_⟩
    · simp [hq j (by omega),hr j (by omega)]
    · simp [hx i (by omega), hy i (by omega)]
    · intro c
      filter_upwards [H c,K c,s.sub c (read F (q+r) c) (read F r c)] with k hk lk ht
      have hsub := read_sub F (q+r) r c
      rw [add_sub_cancel_right] at hsub
      rw [← hsub] at ht
      rw [Pi.add_apply,hk,lk,ht,sub_add_cancel]
  neg_mem' := by
    rintro x ⟨q,⟨n,hq⟩,⟨m,hx⟩,H⟩
    refine ⟨(0 : Vec)-q, ⟨n,fun j hj => ?_⟩, ⟨m,fun i hi => ?_⟩, ?_⟩
    · simp [hq j hj]
    · simp [hx i hi]
    · intro c
      filter_upwards [H c,s.sub c (read F 0 c) (read F q c)] with k hk ht
      rw [Pi.neg_apply, hk,read_sub, ht, read_zero F 0 c rfl rfl, s.zero,zero_sub]

def lift (F : Link) (q : Vec) : s.Space := fun i => s.get (read F q i.1) i

theorem lift_tells (F : Link) (q : Vec) (h : Bounded q) : s.Tells F (s.lift F q) q := by
  refine ⟨h,?_,fun b => Eventually.of_forall fun _ => rfl⟩
  obtain ⟨n,hn⟩ := h
  exact ⟨n, fun i hi => by
    rw [lift, read_zero F q i.1 (hn _ hi) (hn _ (by omega)),s.zero]⟩

def pureLift (F : Link) (q : Vec) (h : Bounded q) : s.group F :=
  ⟨s.lift F q, q, s.lift_tells F q h⟩

end Samples
end CoHopf

#print axioms CoHopf.Samples.detects
#print axioms CoHopf.Samples.nat
#print axioms CoHopf.readA
#print axioms CoHopf.readB
#print axioms CoHopf.read_sub
#print axioms CoHopf.read_zero
#print axioms CoHopf.spike_bdd
#print axioms CoHopf.bounded_mul
#print axioms CoHopf.read_mul
#print axioms CoHopf.scalar_compat
#print axioms CoHopf.Samples.unique
#print axioms CoHopf.Samples.lift_tells
