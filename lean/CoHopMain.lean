import CoHopProjection
import CoHopRegular
/-!
Question 1.8 of Paolini and Shelah. The complement of the class of
co-Hopfian abelian group laws on the naturals is analytic. Every set of
Baire space with analytic complement continuously reduces to this class,
with all values in the space of abelian group laws.
-/
noncomputable section
open MeasureTheory
namespace CoHopf

theorem hardness (A : Set Baire) (hA : AnalyticSet Aᶜ) :
    ∃ F : Baire → Table, Continuous F ∧ (∀ x, Abelian (F x)) ∧
      ∀ x, x ∈ A ↔ NoProper (F x) := by
  rw [AnalyticSet] at hA
  rcases hA with he | ⟨h,hc,he⟩
  · let T : Tree := fun _ => False
    have ht : ClosedTree T := fun _ h => h
    have hw : ¬ Path T := by rintro ⟨b,hb⟩; exact (hb 0).1
    have hm := (samples.law_criterion ht).mpr hw
    refine ⟨fun _ => samples.law T,continuous_const,fun _ => hm.1,?_⟩
    intro x
    refine ⟨fun _ => hm.2,fun _ => ?_⟩
    by_contra hn
    have hc : x ∈ Aᶜ := hn
    rw [he] at hc
    exact hc
  · refine ⟨fun x => samples.law (probe h x),probe_continuous samples h,
      fun _ => samples.law_abelian _,?_⟩
    intro x
    have e := samples.law_criterion (probe_closed h x)
    rw [probe_iff hc,he,Set.mem_compl_iff,not_not] at e
    exact ⟨fun hx => (e.mpr hx).2, fun hn => e.mp ⟨samples.law_abelian _,hn⟩⟩

/-- No parameter or oracle for a separating family occurs in the statement. -/
theorem complete_coanalytic :
    AnalyticSet targetᶜ ∧
    ∀ A : Set (ℕ → ℕ), AnalyticSet Aᶜ → ∃ F : (ℕ → ℕ) → (ℕ → ℕ → ℕ),
      Continuous F ∧ (∀ x, Abelian (F x)) ∧ F ⁻¹' target = A := by
  refine ⟨upper,fun A hA => ?_⟩
  obtain ⟨F,hc,ha,he⟩ := hardness A hA
  refine ⟨F,hc,ha,?_⟩
  ext x
  exact ⟨fun hx => (he x).mpr hx.2,fun hx => ⟨ha x,(he x).mp hx⟩⟩

/-- The same assertion with the homomorphism and quantifier tests exposed. -/
theorem question_1_8 :
    AnalyticSet {l : ℕ → ℕ → ℕ | ¬ (Abelian l ∧
      ∀ f : ℕ → ℕ, (∀ i j, f (l i j) = l (f i) (f j)) →
        Function.Injective f → Function.Surjective f)} ∧
    ∀ A : Set (ℕ → ℕ), AnalyticSet Aᶜ → ∃ L : (ℕ → ℕ) → (ℕ → ℕ → ℕ),
      Continuous L ∧ (∀ x, Abelian (L x)) ∧
      ∀ x, x ∈ A ↔ (∀ f : ℕ → ℕ, (∀ i j, f (L x i j) = L x (f i) (f j)) →
        Function.Injective f → Function.Surjective f) :=
  ⟨upper,hardness⟩

/-- One realization with every prime present. -/
theorem one_family :
    (∀ p : ℕ, p.Prime → ∃ i, samples.p i = p) ∧
    (∀ i j, Window (fun T => samples.law T i j)) ∧
    (∀ T, ClosedTree T → (NoProper (samples.law T) ↔ ¬ Path T)) ∧
    (∀ T U : Tree, T ≠ U →
      ∀ f : samples.group (links T) →+ samples.group (links U),
      ∀ x, ∃ n : ℕ, 0 < n ∧ n • f x = 0) ∧
    (∀ T : Tree, ∀ f : samples.group (links T) →+ samples.group (links T),
      Function.Surjective f → Function.Injective f) ∧
    (∀ T, ClosedTree T → (UnitReg (samples.group (links T)) ↔ ¬ Path T)) := by
  refine ⟨all_primes,samples.law_window,?_,fun _ _ h => samples.torsion_image h,
    fun _ => samples.surj_inj,fun _ ht => (samples.regular_tests ht).1⟩
  intro T ht
  exact (table_transfer (samples.codes (links T))).trans (samples.reduction _ ht)

end CoHopf

#print axioms CoHopf.hardness
#print axioms CoHopf.complete_coanalytic
#print axioms CoHopf.question_1_8
#print axioms CoHopf.one_family
