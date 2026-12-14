import CoHopBlocks
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.List
/-!
Simultaneous finite tests. Evaluate a nonzero polynomial product over
the rationals first. The resulting rational values have finitely many
bad primes, including the primes that divide a denominator.
-/
noncomputable section
open MvPolynomial Filter
namespace CoHopf

instance polyCount : Countable RingP := by
  change Countable ((Label →₀ ℕ) →₀ ℚ)
  infer_instance

def numbering (α : Type*) [Countable α] [Infinite α] : α ≃ ℕ := by
  letI := Encodable.ofCountable α
  letI := Denumerable.ofEncodableOfInfinite α
  exact Denumerable.eqv α

theorem separate (S : Finset RingP) :
    ∃ v : Label → ℚ, ∀ a ∈ S, a ≠ 0 → eval v a ≠ 0 := by
  classical
  let s := S.erase 0
  have hn : (∏ a ∈ s, a) ≠ (0 : RingP) :=
    Finset.prod_ne_zero_iff.mpr fun _ ha => (Finset.mem_erase.mp ha).1
  have he : ∃ v : Label → ℚ, eval v (∏ a ∈ s, a) ≠ 0 := by
    by_contra h
    apply hn
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    exact of_not_not (fun hv => h ⟨v,hv⟩)
  obtain ⟨v,hv⟩ := he
  rw [map_prod] at hv
  exact ⟨v,fun a ha hz => Finset.prod_ne_zero_iff.mp hv a (Finset.mem_erase.mpr ⟨hz,ha⟩)⟩

structure Tests (p : ℕ) (S : Finset RingP) (e : RingP → ZMod p) : Prop where
  zero : e 0 = 0
  one : e 1 = 1
  sub : ∀ a ∈ S, ∀ b ∈ S, e (a-b) = e a - e b
  mul : ∀ a ∈ S, ∀ b ∈ S, e (a*b) = e a * e b
  nz : ∀ a ∈ S, a ≠ 0 → e a ≠ 0

def Good (p : ℕ) (S : Finset RingP) : Prop := ∃ e, Tests p S e

theorem good_empty (p : ℕ) (hp : p.Prime) : Good p ∅ := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨fun a => (↑(eval (fun _ => 0) a) : ZMod p), ?_,?_,?_,?_,?_⟩ <;> simp

theorem finite_tests (S : Finset RingP) : ∃ N : ℕ, ∀ p > N, p.Prime → Good p S := by
  obtain ⟨v,hv⟩ := separate S
  let q := fun a : RingP => eval v a
  let w := fun a : RingP => (q a).den + (q a).num.natAbs
  refine ⟨S.sup w,?_⟩
  intro p hp hp'
  letI : Fact p.Prime := ⟨hp'⟩
  have sm (a : RingP) (ha : a ∈ S) : (q a).den + (q a).num.natAbs < p :=
    lt_of_le_of_lt (Finset.le_sup (f := w) ha) hp
  have den (a : RingP) (ha : a ∈ S) : ((q a).den : ZMod p) ≠ 0 := by
    intro h
    have t := Nat.le_of_dvd (q a).den_pos ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
    have := sm a ha
    omega
  refine ⟨fun a => (↑(eval v a) : ZMod p), by simp, by simp, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [map_sub]
    exact Rat.cast_sub_of_ne_zero (den a ha) (den b hb)
  · intro a ha b hb
    rw [map_mul]
    exact Rat.cast_mul_of_ne_zero (den a ha) (den b hb)
  · intro a ha hn
    have hz : (q a).num ≠ 0 := Rat.num_ne_zero.mpr (hv a ha hn)
    have he : ((q a).num : ZMod p) ≠ 0 := by
      intro h
      have ht := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp h)
      rw [Int.natAbs_ofNat] at ht
      have t := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz)) ht
      have := sm a ha
      omega
    rw [Rat.cast_def]
    exact div_ne_zero he (den a ha)

end CoHopf

#print axioms CoHopf.separate
#print axioms CoHopf.good_empty
#print axioms CoHopf.finite_tests
