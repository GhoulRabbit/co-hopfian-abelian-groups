import CoHopUpper
/-!
A continuous map of Baire space gives a tree of simultaneous finite
approximations to an input and a proposed output. Its branches code
preimages. This supplies the hardness step without assuming completeness
of the set of well-founded trees.
-/
noncomputable section
open Filter Topology MeasureTheory
namespace CoHopf

def probe (h : Baire → Baire) (x : Baire) : Tree := fun w =>
  ∃ y : Baire, ∀ i < w.length, w[i]? = some (y i) ∧ h y i = x i

theorem probe_closed (h : Baire → Baire) (x : Baire) : ClosedTree (probe h x) := by
  rintro w ⟨y,hy⟩
  refine ⟨y,fun i hi => ?_⟩
  rw [List.length_dropLast] at hi
  rw [List.getElem?_dropLast,if_pos hi]
  exact hy i (by omega)

theorem probe_hit (h : Baire → Baire) (y : Baire) : Path (probe h (h y)) := by
  let b := fun n => (List.range n).map y
  refine ⟨b,fun n => ⟨⟨y,?_⟩,by simp [b],?_⟩⟩
  · intro i hi
    exact ⟨by rw [List.getElem?_eq_getElem hi];simp [b],rfl⟩
  · simp [b,List.range_succ,List.dropLast_concat]

theorem stable_digit {T : Tree} {b : ℕ → Word}
    (hb : ∀ n, T (b n) ∧ (b n).length = n ∧ (b (n+1)).dropLast = b n)
    (i n : ℕ) (hin : i+1 ≤ n) : (b n)[i]? = (b (i+1))[i]? := by
  induction n,hin using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h := congrArg (fun w : Word => w[i]?) (hb n).2.2
    change (b (n+1)).dropLast[i]? = (b n)[i]? at h
    rw [List.getElem?_dropLast,(hb (n+1)).2.1,if_pos (by omega)] at h
    exact h.trans ih

theorem probe_iff {h : Baire → Baire} (hc : Continuous h) (x : Baire) :
    Path (probe h x) ↔ x ∈ Set.range h := by
  constructor
  · rintro ⟨b,hb⟩
    have hy (n : ℕ) : ∃ y : Baire, ∀ i < (b n).length,
        (b n)[i]? = some (y i) ∧ h y i = x i := (hb n).1
    let y := fun n => (hy n).choose
    have he (i n : ℕ) (hn : i+1 ≤ n) : (b n)[i]? = some (y n i) ∧ h (y n) i = x i :=
      (hy n).choose_spec i (by rw [(hb n).2.1];omega)
    let z := fun i => y (i+1) i
    have hz : Tendsto y atTop (𝓝 z) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop (i+1)] with n hn
      exact Option.some.inj ((he i n hn).1.symm.trans
        ((stable_digit hb i n hn).trans (he i (i+1) le_rfl).1))
    have hx : Tendsto (h ∘ y) atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop (i+1)] with n hn using (he i n hn).2
    exact ⟨z,tendsto_nhds_unique ((hc.tendsto z).comp hz) hx⟩
  · rintro ⟨y,rfl⟩
    exact probe_hit h y

theorem probe_near (h : Baire → Baire) (x : Baire) (w : Word) :
    ∀ᶠ z in 𝓝 x, probe h z w ↔ probe h x w := by
  have e : ∀ᶠ z in 𝓝 x, ∀ i ∈ Finset.range w.length, z i = x i := by
    apply (Finset.eventually_all _).mpr
    intro i _
    exact ((continuous_apply i).tendsto x).eventually (p := fun t => t = x i)
      (by rw [nhds_discrete]; exact eventually_pure.mpr rfl)
  filter_upwards [e] with z hz
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,fun i hi => ⟨(hy i hi).1,(hy i hi).2.trans (hz i (Finset.mem_range.mpr hi))⟩⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,fun i hi => ⟨(hy i hi).1,(hy i hi).2.trans (hz i (Finset.mem_range.mpr hi)).symm⟩⟩

theorem probe_continuous (s : Samples) (h : Baire → Baire) :
    Continuous (fun x => s.law (probe h x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨S,hS⟩ := s.law_window i j
  have e : ∀ᶠ z in 𝓝 x, Coincide S (probe h z) (probe h x) :=
    S.eventually_all.mpr (fun w _ => probe_near h x w)
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [e] with z hz using hS _ _ hz

end CoHopf

#print axioms CoHopf.probe_closed
#print axioms CoHopf.probe_hit
#print axioms CoHopf.stable_digit
#print axioms CoHopf.probe_iff
#print axioms CoHopf.probe_near
#print axioms CoHopf.probe_continuous
