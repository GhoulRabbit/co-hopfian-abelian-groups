import CoHopWindow
/-!
The prime-order construction produces reduced Hopfian groups. Even
without injectivity, a map between different members takes every input
to a torsion element. Its image need not have a common exponent.
-/
noncomputable section
open Filter MvPolynomial
namespace CoHopf

theorem zero_below {F : Link} {r : Vec} (hc : Compatible F r) {a b : ℕ}
    (hab : a ≤ b) (hb : r b = 0) : r a = 0 := by
  induction b,hab using Nat.le_induction with
  | base => exact hb
  | succ n _ ih =>
    apply ih
    rw [← hc n,hb,map_zero]

theorem zero_cross {T U : Tree} (h : T ≠ U) {r : Vec} (hc : Cross (links T) (links U) r) :
    r = 0 := by
  have hw : ∃ w, ¬ (T w ↔ U w) := by
    by_contra hn
    exact h (funext fun w => propext (of_not_not fun e => hn ⟨w,e⟩))
  obtain ⟨w,hw⟩ := hw
  funext i
  obtain ⟨n,hn,he⟩ := repeat_high w i
  apply zero_below hc.1 hn
  have e := hc.2 n (X none)
  by_cases ht : T w
  · have hu : ¬ U w := fun hu => hw (iff_of_true ht hu)
    simpa [links,parent,bind₁_X_right,replace,mark,he,ht,hu] using e
  · have hu : U w := of_not_not (fun hu => hw (iff_of_false ht hu))
    simpa [links,parent,bind₁_X_right,replace,mark,he,ht,hu] using e.symm

namespace Samples
variable (s : Samples) {F H : Link}

theorem reduced (x : s.group F) (h : ∀ n : ℕ, 0 < n → ∃ y, n • y = x) : x = 0 := by
  apply Subtype.ext
  funext i
  exact (s.ker_eq i x).mpr (h _ (s.prime i).pos)

theorem coeff_onto (f : s.group F →+ s.group H) (hf : Function.Surjective f) (i : Idx) :
    s.coeff f i ≠ 0 := by
  obtain ⟨x,hx⟩ := hf (s.unitPt H i)
  have e := s.diagonal f x i
  rw [hx] at e
  change s.atom i i = _ at e
  intro h
  rw [s.atom_self,h,zero_mul] at e
  exact one_ne_zero e

theorem surj_inj (f : s.group F →+ s.group H) (hf : Function.Surjective f) :
    Function.Injective f := by
  intro x y he
  apply Subtype.ext
  funext i
  apply mul_left_cancel₀ (s.coeff_onto f hf i)
  rw [← s.diagonal, ← s.diagonal, he]

theorem finite_torsion (x : s.group F) (hd : s.FinitePart x.val) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  classical
  let S := (s.support_finite hd).toFinset
  refine ⟨∏ i ∈ S, s.p i,Finset.prod_pos (fun i _ => (s.prime i).pos),?_⟩
  apply Subtype.ext
  funext i
  change (∏ j ∈ S, s.p j) • x.val i = 0
  by_cases hi : x.val i = 0
  · simp [hi]
  · have hmem : i ∈ S := (s.support_finite hd).mem_toFinset.mpr hi
    have h0 := (CharP.cast_eq_zero_iff (ZMod (s.p i)) (s.p i) _).mpr
      (Finset.dvd_prod_of_mem s.p hmem)
    rw [nsmul_eq_mul,h0,zero_mul]

theorem torsion_image {T U : Tree} (h : T ≠ U)
    (f : s.group (links T) →+ s.group (links U)) (x : s.group (links T)) :
    ∃ n : ℕ, 0 < n ∧ n • f x = 0 := by
  obtain ⟨r,hr,hc⟩ := s.extract f
  have he := zero_cross h hc
  obtain ⟨q,hq⟩ := x.property
  have hy := s.out f (r := r) (fun n => hr (n,false)) hq.2.2
  rw [he,zero_mul] at hy
  apply s.finite_torsion
  refine ⟨hy.2.1,fun b => ?_⟩
  filter_upwards [hy.2.2 b] with k hk
  rwa [read_zero _ 0 _ rfl rfl,s.zero] at hk

theorem ker_square (f : s.group F →+ s.group F) (x : s.group F) :
    f (f x) = 0 ↔ f x = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have he := s.diagonal f (f x) i
    rw [h] at he
    by_cases hf : s.coeff f i = 0
    · rw [s.diagonal,hf,zero_mul]; rfl
    · exact (mul_eq_zero.mp he.symm).resolve_left hf
  · intro h
    rw [h,map_zero]

end Samples
end CoHopf

#print axioms CoHopf.zero_below
#print axioms CoHopf.zero_cross
#print axioms CoHopf.Samples.reduced
#print axioms CoHopf.Samples.coeff_onto
#print axioms CoHopf.Samples.surj_inj
#print axioms CoHopf.Samples.finite_torsion
#print axioms CoHopf.Samples.torsion_image
#print axioms CoHopf.Samples.ker_square
