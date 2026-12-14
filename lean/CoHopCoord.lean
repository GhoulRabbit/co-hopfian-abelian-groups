import CoHopBlocks
/-!
The kernel of reduction at i is exactly p_i G. Dividing a vector by p_i
off i gives a candidate. To put it back in G we use the same scalar in
each polynomial coordinate. The argument allows different link systems
on the source and target.
-/
noncomputable section
open Filter MvPolynomial
namespace CoHopf.Samples
variable (s : Samples)

theorem away (i j : Idx) (h : j ≠ i) : (s.p i : ZMod (s.p j)) ≠ 0 :=
  ((ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.coprime_primes (s.prime i) (s.prime j)).mpr
      (fun e => h (s.inj e.symm)))).ne_zero

def divOff (i : Idx) (x : s.Space) : s.Space := fun j => x j / (s.p i : ZMod (s.p j))

theorem divOff_mem {F : Link} (i : Idx) (x : s.group F) : s.divOff i x.val ∈ s.group F := by
  obtain ⟨q,hq,⟨d,hd⟩,hx⟩ := x.property
  let r : Vec := fun _ => C (s.p i : ℚ)⁻¹
  have hc : Compatible F r := scalar_compat F _
  refine ⟨r*q, bounded_mul r hq, ⟨d, fun j hj => ?_⟩, ?_⟩
  · simp [divOff,hd j hj]
  · intro b
    have e : (s.p i : RingP) * read F (r*q) b = read F q b := by
      rw [read_mul hc, ← mul_assoc]
      have t : (s.p i : RingP) * r b.1 = 1 := by
        have hm : (s.p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (s.prime i).ne_zero
        change (s.p i : RingP) * C (s.p i : ℚ)⁻¹ = 1
        rw [← map_natCast (C : ℚ →+* RingP), ← map_mul, mul_inv_cancel₀ hm, map_one]
      rw [t,one_mul]
    filter_upwards [hx b,s.nat b (s.p i),s.mul b (s.p i) (read F (r*q) b),
      eventually_ne_atTop i.2] with k hk hn hmul hi
    rw [e,hn] at hmul
    have hi' : (b,k) ≠ i := fun he => hi (congrArg Prod.snd he)
    apply mul_left_cancel₀ (s.away _ _ hi')
    rw [divOff,mul_div_cancel₀ _ (s.away _ _ hi'),hk,hmul]

theorem ker_eq {F : Link} (i : Idx) (x : s.group F) :
    x.val i = 0 ↔ ∃ y : s.group F, s.p i • y = x := by
  constructor
  · intro hx
    refine ⟨⟨s.divOff i x.val,s.divOff_mem i x⟩,?_⟩
    apply Subtype.ext
    funext j
    change s.p i • s.divOff i x.val j = x.val j
    rw [nsmul_eq_mul]
    by_cases h : j = i
    · subst j
      rw [ZMod.natCast_self,zero_mul,hx]
    · exact mul_div_cancel₀ _ (s.away i j h)
  · rintro ⟨y,rfl⟩
    change s.p i • y.val i = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem ker_pres {F H : Link} (f : s.group F →+ s.group H) (i : Idx)
    {x : s.group F} (hx : x.val i = 0) : (f x).val i = 0 := by
  obtain ⟨y,hy⟩ := (s.ker_eq i x).mp hx
  exact (s.ker_eq i (f x)).mpr ⟨f y, (map_nsmul f _ _).symm.trans (congrArg f hy)⟩

def atom (i : Idx) : s.Space := Pi.single i 1

@[simp] theorem atom_self (i : Idx) : s.atom i i = 1 := Pi.single_eq_same i _

theorem atom_ne {i j : Idx} (h : j ≠ i) : s.atom i j = 0 := Pi.single_eq_of_ne h _

def unitPt (F : Link) (i : Idx) : s.group F :=
  ⟨s.atom i, 0, ⟨0,fun _ _ => rfl⟩, ⟨i.1.1+1,fun j hj => s.atom_ne (by rintro rfl; omega)⟩, by
    intro b
    filter_upwards [eventually_ne_atTop i.2] with k hk
    rw [read_zero F 0 b rfl rfl,s.zero]
    exact s.atom_ne (fun e => hk (congrArg Prod.snd e))⟩

def coeff {F H : Link} (f : s.group F →+ s.group H) : s.Space :=
  fun i => (f (s.unitPt F i)).val i

theorem diagonal {F H : Link} (f : s.group F →+ s.group H) (x : s.group F) (i : Idx) :
    (f x).val i = s.coeff f i * x.val i := by
  let m := (x.val i).val
  have hm : (m : ZMod (s.p i)) = x.val i := ZMod.natCast_zmod_val _
  have h : (x - m • s.unitPt F i).val i = 0 := by
    change x.val i - m • s.atom i i = 0
    rw [nsmul_eq_mul,atom_self,mul_one,hm,sub_self]
  have t := s.ker_pres f i h
  rw [map_sub,map_nsmul] at t
  change (f x).val i - m • s.coeff f i = 0 at t
  rw [nsmul_eq_mul,hm,mul_comm] at t
  exact sub_eq_zero.mp t

theorem inj_nz {F H : Link} (f : s.group F →+ s.group H) (hf : Function.Injective f)
    (i : Idx) : s.coeff f i ≠ 0 := by
  intro he
  have hz : f (s.unitPt F i) = 0 := by
    apply Subtype.ext
    funext j
    rw [s.diagonal]
    change s.coeff f j * s.atom i j = 0
    by_cases h : j = i
    · subst j
      rw [he,zero_mul]
    · rw [s.atom_ne h,mul_zero]
  have hu := hf (hz.trans (map_zero f).symm)
  have hu' : s.atom i i = 0 := congrArg (fun x : s.group F => x.val i) hu
  exact one_ne_zero ((s.atom_self i).symm.trans hu')
end CoHopf.Samples

#print axioms CoHopf.Samples.away
#print axioms CoHopf.Samples.divOff_mem
#print axioms CoHopf.Samples.ker_eq
#print axioms CoHopf.Samples.ker_pres
#print axioms CoHopf.Samples.atom_self
#print axioms CoHopf.Samples.atom_ne
#print axioms CoHopf.Samples.diagonal
#print axioms CoHopf.Samples.inj_nz
