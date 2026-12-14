import CoHopRigidity
/-!
In the same groups, co-Hopfianity, stabilization of the images of
powers, stabilization at the first step, regularity and unit-regularity
coincide. The unit used in the forward direction is the reciprocal
multiplier on the support, completed by one off the support.
-/
noncomputable section
open Filter MvPolynomial
namespace CoHopf

section
variable (G : Type*) [AddCommGroup G]

def UnitReg : Prop :=
  ∀ f : G →+ G, ∃ g : G →+ G, Function.Bijective g ∧ ∀ x, f (g (f x)) = f x

def Reg : Prop := ∀ f : G →+ G, ∃ g : G →+ G, ∀ x, f (g (f x)) = f x

def FirstImage : Prop := ∀ f : G →+ G, Set.range f = Set.range (fun x => f (f x))

def Stable : Prop := ∀ f : G →+ G, ∃ n : ℕ,
  Set.range ((⇑f)^[n]) = Set.range ((⇑f)^[n+1])

theorem reg_of_unitReg (h : UnitReg G) : Reg G := by
  intro f
  obtain ⟨g,_,hg⟩ := h f
  exact ⟨g,hg⟩

theorem stable_of_first (h : FirstImage G) : Stable G := fun f => ⟨1, h f⟩

theorem coHopfian_of_stable (h : Stable G) : CoHopfian G := by
  intro f hf y
  obtain ⟨n,hn⟩ := h f
  have hy : f^[n] y ∈ Set.range ((⇑f)^[n+1]) := hn ▸ Set.mem_range_self y
  obtain ⟨x,hx⟩ := hy
  rw [Function.iterate_succ_apply] at hx
  exact ⟨x,(hf.iterate n) hx⟩
end

namespace Samples
variable (s : Samples) {F : Link} {T : Tree}

theorem commute (f g : s.group F →+ s.group F) (x : s.group F) :
    f (g x) = g (f x) := by
  apply Subtype.ext
  funext i
  simp only [s.diagonal]
  exact mul_left_comm _ _ _

theorem first_reg (h : Reg (s.group F)) : FirstImage (s.group F) := by
  intro f
  obtain ⟨g,hg⟩ := h f
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨g y, by change f (f (g y)) = f y; rw [← s.commute g f y]; exact hg y⟩
  · rintro ⟨y,rfl⟩
    exact ⟨f y,rfl⟩

def patch (u : s.Space) : s.Space := fun i => if u i = 0 then 1 else (u i)⁻¹

theorem patch_nz (u : s.Space) (i : Idx) : s.patch u i ≠ 0 := by
  unfold patch
  split
  · exact one_ne_zero
  · exact inv_ne_zero (by assumption)

theorem patch_rep {u : s.Space} {a : ℚ} (h : s.Rep u (fun _ => C a)) :
    ∃ b : ℚ, s.Rep (s.patch u) (fun _ => C b) := by
  by_cases ha : a = 0
  · subst a
    refine ⟨1,fun b => ?_⟩
    filter_upwards [h b] with k hk
    simp [patch,hk,s.zero,s.one]
  · refine ⟨a⁻¹,fun b => ?_⟩
    filter_upwards [s.inverse_rep h ha b,h b,s.nz b (C a) (by simpa using ha)] with k hi hu hn
    have he : u (b,k) ≠ 0 := hu ▸ hn
    rw [patch,if_neg he]
    exact hi

theorem unitReg_of_wf (ht : ClosedTree T) (hw : ¬ Path T) :
    UnitReg (s.group (links T)) := by
  intro f
  obtain ⟨r,hr,hc⟩ := s.extract f
  obtain ⟨a,ha⟩ := constants_of_no_path ht hw hc.1
  have h : s.Rep (s.coeff f) (fun _ => C a) := by
    rw [← show r = fun _ => C a from funext ha]
    exact hr
  obtain ⟨b,hb⟩ := s.patch_rep h
  let g := s.realize hb (selfCross (scalar_compat (links T) b))
  have hg : Function.Injective g := s.realize_inj _ _ (s.patch_nz _)
  refine ⟨g,⟨hg, (s.reduction (mark T) ht).mpr hw g hg⟩,fun x => ?_⟩
  apply Subtype.ext
  funext i
  rw [s.diagonal]
  change s.coeff f i * (s.patch (s.coeff f) i * (f x).val i) = (f x).val i
  by_cases he : s.coeff f i = 0
  · rw [s.diagonal,he,zero_mul,zero_mul]
  · rw [patch,if_neg he,←mul_assoc,mul_inv_cancel₀ he,one_mul]

theorem regular_tests (ht : ClosedTree T) :
    let G := s.group (links T)
    (UnitReg G ↔ ¬ Path T) ∧ (Reg G ↔ ¬ Path T) ∧ (FirstImage G ↔ ¬ Path T) ∧
    (Stable G ↔ ¬ Path T) := by
  let G := s.group (links T)
  have hs : Stable G → ¬ Path T := fun h =>
    (s.reduction _ ht).mp (coHopfian_of_stable G h)
  have hf : FirstImage G → ¬ Path T := fun h => hs (stable_of_first G h)
  have hr : Reg G → ¬ Path T := fun h => hf (s.first_reg h)
  have hu : ¬ Path T → UnitReg G := s.unitReg_of_wf ht
  have hr' : ¬ Path T → Reg G := fun h => reg_of_unitReg G (hu h)
  have hf' : ¬ Path T → FirstImage G := fun h => s.first_reg (hr' h)
  exact ⟨⟨fun h => hr (reg_of_unitReg _ h),hu⟩,⟨hr,hr'⟩,⟨hf,hf'⟩,
    ⟨hs, fun h => stable_of_first _ (hf' h)⟩⟩
end Samples
end CoHopf

#print axioms CoHopf.reg_of_unitReg
#print axioms CoHopf.stable_of_first
#print axioms CoHopf.coHopfian_of_stable
#print axioms CoHopf.Samples.commute
#print axioms CoHopf.Samples.first_reg
#print axioms CoHopf.Samples.patch_nz
#print axioms CoHopf.Samples.patch_rep
#print axioms CoHopf.Samples.unitReg_of_wf
#print axioms CoHopf.Samples.regular_tests
