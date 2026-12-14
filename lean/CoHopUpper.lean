import CoHopTables
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Nat
/-!
The upper bound in the full space of binary tables. We include the
abelian group axioms in the target, so the complement also contains
ill-formed tables. Its witnesses form a Borel set in a Polish product.
-/
noncomputable section
open Filter Topology MeasureTheory
namespace CoHopf

abbrev Baire := ℕ → ℕ

section
variable {X : Type*} [MeasurableSpace X]

theorem bAll {p : ℕ → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∀ i, p i x} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter h

theorem bEx {p : ℕ → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∃ i, p i x} := by
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion h

theorem bAnd {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := hp.inter hq

theorem bOr {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∨ q x} := hp.union hq

theorem bNot {p : X → Prop} (hp : MeasurableSet {x | p x}) :
    MeasurableSet {x | ¬ p x} := hp.compl

end

theorem app {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → ℕ → Y} {g : X → ℕ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have e : ∀ᶠ z in 𝓝 x, g z = g x :=
    (hg.tendsto x).eventually (p := fun v => v = g x) (by rw [nhds_discrete]; exact eventually_pure.mpr rfl)
  apply ((continuous_apply (g x)).comp hf).continuousAt.congr
  filter_upwards [e] with z hz
  simp [hz]

theorem bEq {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f g : X → ℕ} (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet {x | f x = g x} := (isClosed_eq hf hg).measurableSet

theorem abelian_borel : MeasurableSet {l : Table | Abelian l} := by
  unfold Abelian
  apply bAnd
  · exact bAll fun _ => bAll fun _ => bEq (continuous_apply_apply _ _) (continuous_apply_apply _ _)
  apply bAnd
  · apply bAll
    intro i
    apply bAll
    intro j
    apply bAll
    intro k
    exact bEq (app (app continuous_id (continuous_apply_apply i j)) continuous_const)
      (app (continuous_apply i) (continuous_apply_apply j k))
  · apply bEx
    intro e
    exact bAnd (bAll fun _ => bEq (continuous_apply_apply _ _) continuous_const)
      (bAll fun _ => bEx fun _ => bEq (continuous_apply_apply _ _) continuous_const)

def BadPair (p : Table × Baire) : Prop :=
  (¬ Abelian p.1) ∨ (Preserves p.1 p.1 p.2 ∧
  (∀ i j, p.2 i ≠ p.2 j ∨ i = j) ∧ ¬ Function.Surjective p.2)

theorem bad_borel : MeasurableSet {p | BadPair p} := by
  have l (i j : ℕ) : Continuous (fun p : Table × Baire => p.1 i j) :=
    (continuous_apply_apply i j).comp continuous_fst
  have f (i : ℕ) : Continuous (fun p : Table × Baire => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  unfold BadPair
  apply bOr
  · exact bNot (abelian_borel.preimage measurable_fst)
  apply bAnd
  · unfold Preserves
    exact bAll fun i => bAll fun j => bEq (app continuous_snd (l i j))
      (app (app continuous_fst (f i)) (f j))
  · apply bAnd
    · exact bAll fun i => bAll fun j =>
        bOr (bNot (bEq (f i) (f j))) (bEq continuous_const continuous_const)
    · unfold Function.Surjective
      exact bNot (bAll fun _ => bEx fun i => bEq (f i) continuous_const)

theorem upper : AnalyticSet targetᶜ := by
  have e : targetᶜ = Prod.fst '' {p | BadPair p} := by
    ext l
    constructor
    · intro h
      change ¬ (Abelian l ∧ NoProper l) at h
      by_cases ha : Abelian l
      · have hn : ¬ NoProper l := fun t => h ⟨ha,t⟩
        unfold NoProper at hn
        push_neg at hn
        obtain ⟨f,hf,hi,hs⟩ := hn
        exact ⟨(l,f),Or.inr ⟨hf,fun i j => or_iff_not_imp_left.mpr
          (fun he => hi (of_not_not he)),hs⟩,rfl⟩
      · exact ⟨(l,id),Or.inl ha,rfl⟩
    · rintro ⟨⟨l,f⟩,h,rfl⟩ ⟨ha,hn⟩
      rcases h with h | ⟨hf,hi,hs⟩
      · exact h ha
      · exact hs (hn f hf (fun {i j} he => (hi i j).resolve_left (fun t => t he)))
  rw [e]
  exact bad_borel.analyticSet_image measurable_fst
end CoHopf

#print axioms CoHopf.bAll
#print axioms CoHopf.bEx
#print axioms CoHopf.bAnd
#print axioms CoHopf.bOr
#print axioms CoHopf.bNot
#print axioms CoHopf.app
#print axioms CoHopf.bEq
#print axioms CoHopf.abelian_borel
#print axioms CoHopf.bad_borel
#print axioms CoHopf.upper
