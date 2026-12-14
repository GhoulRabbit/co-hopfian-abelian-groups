import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Invertible
import Mathlib.RingTheory.MvPolynomial.Basic
open MvPolynomial
/-!
Polynomial substitutions associated to a tree. The marker is not needed
for the self-embedding criterion, so its value is an arbitrary rational
at each level. Paths are coded by their successive finite prefixes.
-/
noncomputable section
namespace CoHopf
abbrev Word := List ℕ
abbrev Label := Option Word
abbrev RingP := MvPolynomial Label ℚ
abbrev Tree := Word → Prop

def ClosedTree (T : Tree) : Prop := ∀ s : Word, T s → T s.dropLast

def Path (T : Tree) : Prop :=
  ∃ b : ℕ → Word, ∀ n, T (b n) ∧ (b n).length = n ∧ (b (n+1)).dropLast = b n

def replace (T : Tree) (tag : ℕ → ℚ) (n : ℕ) : Label → RingP
 | none => C (tag n)
 | some t => by
   classical
   exact if T t ∧ t.length = n+1 then X (some t.dropLast) else 0

def parent (T : Tree) (tag : ℕ → ℚ) (n : ℕ) := bind₁ (replace T tag n)

def Compatible (f : ℕ → RingP →ₐ[ℚ] RingP) (r : ℕ → RingP) :=
  ∀ n, f n (r (n+1)) = r n

theorem parent_var {T : Tree} {tag : ℕ → ℚ} {n : ℕ} {q : RingP}
    {i : Label} (h : i ∈ (parent T tag n q).vars) :
    ∃ t : Word, some t ∈ q.vars ∧ T t ∧ t.length = n+1 ∧ i = some t.dropLast := by
  classical
  obtain ⟨j,hj,hi⟩ := mem_vars_bind₁ (replace T tag n) q h
  cases j with
  | none => simp [replace] at hi
  | some t =>
    by_cases ht : T t ∧ t.length = n+1
    · refine ⟨t,hj,ht.1,ht.2,?_⟩
      simpa [replace,ht] using hi
    · simp [replace,ht] at hi

theorem no_vars (q : RingP) (h : ∀ i, i ∉ q.vars) : q = C (constantCoeff q) := by
  have hq := aeval_eq_constantCoeff_of_vars (g := (X : Label → RingP)) (p := q)
    (fun i hi => (h i hi).elim)
  rw [aeval_eq_bind₁, bind₁_X_left] at hq
  exact hq

/-- Add the missing initial levels to an infinite tail. -/
theorem path_of_tail {T : Tree} (ht : ClosedTree T) (k : ℕ)
    (b : ℕ → Word) (hb : ∀ n, T (b n) ∧ (b n).length = k + n ∧ (b (n+1)).dropLast = b n) :
    Path T := by
  induction k generalizing b with
  | zero =>
    exact ⟨b, fun n => ⟨(hb n).1, by simpa using (hb n).2.1, (hb n).2.2⟩⟩
  | succ k ih =>
    let c : ℕ → Word
      | 0 => (b 0).dropLast
      | n+1 => b n
    apply ih c
    intro n
    cases n with
    | zero =>
      exact ⟨ht _ (hb 0).1, by simp [c, List.length_dropLast, (hb 0).2.1], rfl⟩
    | succ n =>
      exact ⟨(hb n).1, by change (b n).length = k+(n+1); rw [(hb n).2.1]; omega,
        (hb n).2.2⟩

theorem path_of_occurrence {T : Tree} (ht : ClosedTree T) {tag : ℕ → ℚ} {r : ℕ → RingP}
    (hr : Compatible (parent T tag) r) {k : ℕ} {i : Label} (hi : i ∈ (r k).vars) :
    Path T := by
  classical
  have step (n : ℕ) (j : Label) (hj : j ∈ (r n).vars) :
      ∃ t : Word, some t ∈ (r (n+1)).vars ∧ T t ∧ t.length = n+1 ∧ j = some t.dropLast :=
    parent_var (T := T) (tag := tag) (n := n) (q := r (n+1)) (by rwa [hr n])
  let S (n : ℕ) := {s : Word // some s ∈ (r n).vars ∧ T s ∧ s.length = n}
  have nxt (n : ℕ) (x : S n) : ∃ y : S (n+1), y.val.dropLast = x.val := by
    obtain ⟨t,hv,hT,hl,he⟩ := step n (some x.val) x.property.1
    exact ⟨⟨t,hv,hT,hl⟩,(Option.some.inj he).symm⟩
  obtain ⟨t,hv,hT,hl,_⟩ := step k i hi
  let b : (n : ℕ) → S ((k+1)+n) :=
    Nat.rec (motive := fun n => S ((k+1)+n)) ⟨t,hv,hT,hl⟩
      (fun n x => (nxt ((k+1)+n) x).choose)
  exact path_of_tail ht (k+1) (fun n => (b n).val)
    (fun n => ⟨(b n).property.2.1, (b n).property.2.2,
      (nxt ((k+1)+n) (b n)).choose_spec⟩)

theorem constants_of_no_path {T : Tree} (ht : ClosedTree T) (hw : ¬ Path T)
    {tag : ℕ → ℚ} {r : ℕ → RingP} (hr : Compatible (parent T tag) r) :
    ∃ a : ℚ, ∀ n, r n = C a := by
  have he (n : ℕ) := no_vars (r n) (fun _ hi => hw (path_of_occurrence ht hr hi))
  refine ⟨constantCoeff (r 0), ?_⟩
  intro n
  induction n with
  | zero => exact he 0
  | succ n ih =>
    have t := hr n
    rw [he (n+1), parent, bind₁_C_right] at t
    exact (he (n+1)).trans (t.trans ih)

theorem path_multiplier {T : Tree} (tag : ℕ → ℚ) (hb : Path T) :
    ∃ r : ℕ → RingP, Compatible (parent T tag) r ∧ (∀ n, r n ≠ 0) ∧
      ∀ q, r 0 * q ≠ 1 := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨fun n => X (some (b n)), ?_, fun n => X_ne_zero _, ?_⟩
  · intro n
    simp [parent,bind₁_X_right,replace,(hb (n+1)).1,(hb (n+1)).2.1,(hb n).2.2]
  · intro q he
    have t := congrArg (constantCoeff (σ := Label) (R := ℚ)) he
    simp at t
end CoHopf

#print axioms CoHopf.parent_var
#print axioms CoHopf.no_vars
#print axioms CoHopf.path_of_tail
#print axioms CoHopf.path_of_occurrence
#print axioms CoHopf.constants_of_no_path
#print axioms CoHopf.path_multiplier
