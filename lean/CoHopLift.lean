import CoHopRead
/-!
Conversely, a sequence satisfying the two equations lifts to a group
homomorphism. The support of the exceptional coordinates may meet
infinitely many blocks. Only finitely many blocks are active on any input.
-/
noncomputable section
open Filter MvPolynomial
namespace CoHopf.Samples
variable (s : Samples) {F H : Link} {u : s.Space} {r : Vec}

theorem scalar_tells (hu : s.Rep u r) (hc : Cross F H r) {x : s.Space} {q : Vec}
    (hx : s.Tells F x q) : s.Tells H (u*x) (r*q) := by
  obtain ⟨hq,⟨d,hd⟩,hr⟩ := hx
  refine ⟨bounded_mul r hq, ⟨d,fun i hi => ?_⟩, ?_⟩
  · simp [hd i hi]
  · intro b
    filter_upwards [hr b,hu b,s.mul b (r b.1) (read F q b)] with k hk he hm
    rw [Pi.mul_apply,hk,he,read_cross hc,hm]

def realize (hu : s.Rep u r) (hc : Cross F H r) : s.group F →+ s.group H where
  toFun x := ⟨u*x.val, by
    obtain ⟨q,hq⟩ := x.property
    exact ⟨_,s.scalar_tells hu hc hq⟩⟩
  map_zero' := Subtype.ext (mul_zero u)
  map_add' x y := Subtype.ext (mul_add u x.val y.val)

theorem realize_apply (hu : s.Rep u r) (hc : Cross F H r) (x : s.group F) :
    (s.realize hu hc x).val = u*x.val := rfl

theorem realize_inj (hu : s.Rep u r) (hc : Cross F H r) (hn : ∀ i, u i ≠ 0) :
    Function.Injective (s.realize hu hc) := by
  intro x y he
  apply Subtype.ext
  funext i
  apply mul_left_cancel₀ (hn i)
  exact congrArg (fun t : s.group H => t.val i) he

def units (r : Vec) : s.Space := fun i =>
  if s.get (r i.1.1) i = 0 then 1 else s.get (r i.1.1) i

theorem units_nz (r : Vec) (i : Idx) : s.units r i ≠ 0 := by
  unfold units
  split
  · exact one_ne_zero
  · assumption

theorem units_rep (hr : ∀ n, r n ≠ 0) : s.Rep (s.units r) r := by
  intro b
  filter_upwards [s.nz b (r b.1) (hr b.1)] with k hk using if_neg hk

theorem inverse_rep {a : ℚ} (h : s.Rep u (fun _ => C a)) (ha : a ≠ 0) :
    s.Rep u⁻¹ (fun _ => C a⁻¹) := by
  intro b
  filter_upwards [h b,s.mul b (C a) (C a⁻¹)] with k hk he
  rw [← map_mul,mul_inv_cancel₀ ha,map_one,s.one] at he
  rw [Pi.inv_apply,hk]
  exact inv_eq_of_mul_eq_one_right he.symm

theorem const_onto (f : s.group F →+ s.group F) (hf : Function.Injective f)
    {a : ℚ} (h : s.Rep (s.coeff f) (fun _ => C a)) : Function.Surjective f := by
  have hn := s.inj_nz f hf
  have ha : a ≠ 0 := by
    intro he
    apply s.rep_nz h hn 0
    rw [he,map_zero]
  let g := s.realize (s.inverse_rep h ha) (selfCross (scalar_compat F _))
  intro y
  refine ⟨g y, ?_⟩
  apply Subtype.ext
  funext i
  rw [s.diagonal]
  change s.coeff f i * ((s.coeff f i)⁻¹ * y.val i) = y.val i
  rw [← mul_assoc,mul_inv_cancel₀ (hn i),one_mul]

theorem realize_misses (hu : s.Rep u r) (hc : Compatible F r) (hm : ∀ q, r 0*q ≠ 1) :
    ¬ Function.Surjective (s.realize hu (selfCross hc)) := by
  intro hon
  obtain ⟨x,hx⟩ := hon (s.pureLift F (spike 0 1) (spike_bdd 0 1))
  obtain ⟨q,hq⟩ := x.property
  have hout := (s.scalar_tells hu (selfCross hc) hq).2.2
  rw [← s.realize_apply hu (selfCross hc) x,hx] at hout
  have eq := s.unique hout (s.lift_tells F _ (spike_bdd 0 1)).2.2
  apply hm (q 0)
  simpa [spike] using congrFun eq 0

end CoHopf.Samples

#print axioms CoHopf.Samples.scalar_tells
#print axioms CoHopf.Samples.realize_apply
#print axioms CoHopf.Samples.realize_inj
#print axioms CoHopf.Samples.units_nz
#print axioms CoHopf.Samples.units_rep
#print axioms CoHopf.Samples.inverse_rep
#print axioms CoHopf.Samples.const_onto
#print axioms CoHopf.Samples.realize_misses
