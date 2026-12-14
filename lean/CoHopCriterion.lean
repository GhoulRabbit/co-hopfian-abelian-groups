import CoHopLift
/-!
The algebraic reduction, for any separating sample family. In particular
there is no hypothesis on a given endomorphism beyond additivity and
injectivity. The construction of the samples is independent of the tree.
-/
noncomputable section
open MvPolynomial
namespace CoHopf

def CoHopfian (G : Type*) [AddCommGroup G] : Prop :=
  ∀ f : G →+ G, Function.Injective f → Function.Surjective f

namespace Samples
variable (s : Samples) {T : Tree}

theorem branch_failure (tag : ℕ → ℚ) (hb : Path T) :
    ¬ CoHopfian (s.group (parent T tag)) := by
  obtain ⟨r,hc,hn,hm⟩ := path_multiplier tag hb
  have hu := s.units_rep hn
  intro h
  exact s.realize_misses hu hc hm
    (h (s.realize hu (selfCross hc)) (s.realize_inj hu _ (s.units_nz r)))

theorem reduction (tag : ℕ → ℚ) (ht : ClosedTree T) :
    CoHopfian (s.group (parent T tag)) ↔ ¬ Path T := by
  constructor
  · exact fun h hb => s.branch_failure tag hb h
  · intro hw f hf
    obtain ⟨r,hr,hc⟩ := s.extract f
    obtain ⟨a,ha⟩ := constants_of_no_path ht hw hc.1
    have he : r = fun _ => C a := funext ha
    exact s.const_onto f hf (a := a) (he ▸ hr)

theorem marker {U : Tree} {tag tag' : ℕ → ℚ}
    (f : s.group (parent T tag) →+ s.group (parent U tag'))
    (hf : Function.Injective f) : tag = tag' := by
  have e := s.embedding_links f hf
  funext n
  have t := congrArg (fun F : Link => F n (X none)) e
  simpa [parent,bind₁_X_right,replace] using t
end Samples
end CoHopf

#print axioms CoHopf.Samples.branch_failure
#print axioms CoHopf.Samples.reduction
#print axioms CoHopf.Samples.marker
