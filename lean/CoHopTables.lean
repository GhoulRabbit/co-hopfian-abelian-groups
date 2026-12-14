import CoHopWindow
/-!
All tables have domain the naturals. A homomorphism of tables is any
function preserving addition. The transported law is abelian, and all
functions preserving that law give actual additive homomorphisms.
-/
noncomputable section
open Filter
namespace CoHopf

abbrev Table := ℕ → ℕ → ℕ

def Abelian (l : Table) : Prop :=
  (∀ i j, l i j = l j i) ∧ (∀ i j k, l (l i j) k = l i (l j k)) ∧
  ∃ e, (∀ i, l e i = i) ∧ ∀ i, ∃ j, l i j = e

def Preserves (l m : Table) (f : ℕ → ℕ) : Prop :=
  ∀ i j, f (l i j) = m (f i) (f j)

def NoProper (l : Table) : Prop :=
  ∀ f : ℕ → ℕ, Preserves l l f → Function.Injective f → Function.Surjective f

def target : Set Table := {l | Abelian l ∧ NoProper l}

section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : ℕ ≃ G) (d : ℕ ≃ H)

def table : Table := fun i j => e.symm (e i + e j)

theorem table_eval (i j : ℕ) : e (table e i j) = e i + e j := e.apply_symm_apply _

theorem table_abelian : Abelian (table e) := by
  refine ⟨?_,?_,e.symm 0,?_,?_⟩
  · intro i j
    rw [table, add_comm]
    rfl
  · intro i j k
    apply e.injective
    simp only [table_eval,add_assoc]
  · intro i
    apply e.injective
    simp [table_eval]
  · intro i
    exact ⟨e.symm (-e i),by simp [table]⟩

def tableHom {f : ℕ → ℕ} (hf : Preserves (table e) (table d) f) : G →+ H :=
  AddMonoidHom.mk' (fun x => d (f (e.symm x))) (by
    intro x y
    have h := hf (e.symm x) (e.symm y)
    simp only [table,e.apply_symm_apply] at h
    simp only [h,d.apply_symm_apply])

theorem tableHom_inj {f : ℕ → ℕ} (hf : Preserves (table e) (table d) f)
    (hi : Function.Injective f) : Function.Injective (tableHom e d hf) :=
  d.injective.comp (hi.comp e.symm.injective)

theorem table_transfer : NoProper (table e) ↔ CoHopfian G := by
  constructor
  · intro h g hg y
    let f := fun n => e.symm (g (e n))
    have hf : Preserves (table e) (table e) f := by
      intro i j
      simp [f,table,map_add]
    obtain ⟨n,hn⟩ := h f hf (e.symm.injective.comp (hg.comp e.injective)) (e.symm y)
    exact ⟨e n,e.symm.injective hn⟩
  · intro h f hf hi n
    obtain ⟨x,hx⟩ := h (tableHom e e hf) (tableHom_inj e e hf hi) (e n)
    exact ⟨e.symm x,e.injective hx⟩
end

namespace Samples
variable (s : Samples)

def law (T : Tree) := table (s.codes (links T))

theorem law_abelian (T : Tree) : Abelian (s.law T) := table_abelian _

theorem law_criterion {T : Tree} (ht : ClosedTree T) :
    s.law T ∈ target ↔ ¬ Path T := by
  change Abelian _ ∧ NoProper (table (s.codes (links T))) ↔ _
  rw [and_iff_right (s.law_abelian T),table_transfer]
  exact s.reduction _ ht

theorem antichain {T U : Tree} {f : ℕ → ℕ} (hf : Preserves (s.law T) (s.law U) f)
    (hi : Function.Injective f) : T = U :=
  mark_inj (s.marker (tableHom (s.codes (links T)) (s.codes (links U)) hf)
    (tableHom_inj _ _ hf hi))

theorem law_inj : Function.Injective s.law := by
  intro T U he
  exact s.antichain (f := id) (by intro i j; rw [he]; rfl) Function.injective_id

theorem reads_add {F : Link} {x y : s.Space} {q r : Vec} (hx : s.Reads F x q)
    (hy : s.Reads F y r) : s.Reads F (x+y) (q+r) := by
  intro b
  have he := read_sub F (q+r) r b
  rw [add_sub_cancel_right] at he
  filter_upwards [hx b,hy b,s.sub b (read F (q+r) b) (read F r b)] with k hk hl hm
  rw [← he] at hm
  rw [Pi.add_apply,hk,hl,hm,sub_add_cancel]

theorem add_value (T : Tree) (i j : ℕ) :
    s.name (links T) (s.idx (s.law T i j)) =
      s.name (links T) (s.idx i) + s.name (links T) (s.idx j) :=
  congrArg Subtype.val (table_eval (s.codes (links T)) i j)

theorem add_label (T : Tree) (i j : ℕ) :
    (s.idx (s.law T i j)).2.val = (s.idx i).2.val + (s.idx j).2.val := by
  have h := (s.name_tells (links T) (s.idx (s.law T i j))).2.2
  rw [s.add_value] at h
  exact s.unique h (s.reads_add (s.name_tells _ _).2.2 (s.name_tells _ _).2.2)

theorem law_window (i j : ℕ) : Window (fun T => s.law T i j) := by
  let q := (s.idx i).2.val + (s.idx j).2.val
  have hq : Bounded q := by
    unfold q
    rw [← s.add_label (fun _ => False)]
    exact (s.idx _).2.property
  have hsum := (s.name_window (s.idx i)).pair (s.name_window (s.idx j)) (· + ·)
  obtain ⟨S,hS⟩ := hsum.pair (s.lift_window q hq) (· - ·)
  refine ⟨S,fun T U he => ?_⟩
  apply s.idx.injective
  apply Prod.ext
  · apply Subtype.ext
    have h (V : Tree) : (s.idx (s.law V i j)).1.val =
        s.name (links V) (s.idx i) + s.name (links V) (s.idx j) - s.lift (links V) q := by
      rw [← s.add_value, name, s.add_label]
      exact (add_sub_cancel_right _ _).symm
    exact (h T).trans ((hS T U he).trans (h U).symm)
  · exact Subtype.ext ((s.add_label T i j).trans (s.add_label U i j).symm)
end Samples
end CoHopf

#print axioms CoHopf.table_eval
#print axioms CoHopf.table_abelian
#print axioms CoHopf.tableHom_inj
#print axioms CoHopf.table_transfer
#print axioms CoHopf.Samples.law_abelian
#print axioms CoHopf.Samples.law_criterion
#print axioms CoHopf.Samples.antichain
#print axioms CoHopf.Samples.law_inj
#print axioms CoHopf.Samples.reads_add
#print axioms CoHopf.Samples.add_value
#print axioms CoHopf.Samples.add_label
#print axioms CoHopf.Samples.law_window
