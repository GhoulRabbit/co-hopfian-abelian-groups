import CoHopCoord
/-!
An arbitrary additive map is read off on the first block by testing a
single vector at each level. The second block forces compatibility,
including the extra relation for maps between two different systems.
-/
noncomputable section
open Filter MvPolynomial
namespace CoHopf

def Cross (F H : Link) (r : Vec) : Prop :=
  Compatible H r ∧ ∀ n a, r n * F n a = r n * H n a

theorem selfCross {F : Link} {r : Vec} (h : Compatible F r) : Cross F F r :=
  ⟨h,fun _ _ => rfl⟩

theorem read_cross {F H : Link} {r : Vec} (h : Cross F H r) (q : Vec) (b : Block) :
    read H (r*q) b = r b.1 * read F q b := by
  rw [read_mul h.1]
  rcases b with ⟨n,a⟩
  cases a
  · rfl
  · simp only [readB,mul_add,h.2]

namespace Samples
variable (s : Samples) {F H : Link}

def Rep (u : s.Space) (r : Vec) : Prop :=
  ∀ b : Block, ∀ᶠ k in atTop, u (b,k) = s.get (r b.1) (b,k)

def RepA (u : s.Space) (r : Vec) : Prop :=
  ∀ n, ∀ᶠ k in atTop, u ((n,false),k) = s.get (r n) ((n,false),k)

theorem read_A (f : s.group F →+ s.group H) :
    ∃ r : Vec, s.RepA (s.coeff f) r := by
  let v := fun n => s.pureLift F (spike n 1) (spike_bdd n 1)
  have h (n : ℕ) : ∃ q, s.Tells H (f (v n)).val q := (f (v n)).property
  refine ⟨fun n => (h n).choose n, ?_⟩
  intro n
  filter_upwards [(h n).choose_spec.2.2 (n,false)] with k hk
  rw [s.diagonal] at hk
  have hv : (v n).val ((n,false),k) = 1 := by simp [v,pureLift,lift,spike,s.one]
  rw [hv,mul_one,readA] at hk
  exact hk

theorem out (f : s.group F →+ s.group H) {r : Vec} (hu : s.RepA (s.coeff f) r)
    {x : s.group F} {q : Vec} (hx : s.Reads F x.val q) :
    s.Tells H (f x).val (r*q) := by
  obtain ⟨t,ht⟩ := (f x).property
  have h : t = r*q := by
    funext n
    apply s.detects (n,false)
    filter_upwards [ht.2.2 (n,false),hu n,hx (n,false),s.mul (n,false) (r n) (q n)]
      with k hk hk' hxk he
    rw [s.diagonal, hk', hxk,readA, readA] at hk
    rw [Pi.mul_apply,he,hk]
  rw [← h]
  exact ht

theorem read_AB (f : s.group F →+ s.group H) {r : Vec} (hu : s.RepA (s.coeff f) r) :
    s.Rep (s.coeff f) r := by
  rintro ⟨n,a⟩
  cases a
  · exact hu n
  · let x := s.pureLift F (spike n 1) (spike_bdd n 1)
    have hx : s.Reads F x.val (spike n 1) := (s.lift_tells F _ (spike_bdd n 1)).2.2
    filter_upwards [(s.out f hu hx).2.2 (n,true)] with k hk
    rw [s.diagonal] at hk
    have hv : x.val ((n,true),k) = 1 := by simp [x,pureLift,lift,spike,s.one]
    simpa [hv,spike] using hk

theorem equation (f : s.group F →+ s.group H) {r : Vec} (hu : s.Rep (s.coeff f) r)
    (n : ℕ) (a : RingP) : r n * F n a = H n (r (n+1)*a) := by
  let v := spike (n+1) a
  let x := s.pureLift F v (spike_bdd (n+1) a)
  have hx : s.Reads F x.val v := (s.lift_tells F _ (spike_bdd (n+1) a)).2.2
  have hA : s.RepA (s.coeff f) r := fun j => hu (j,false)
  have h1 : read F v (n,true) = F n a := by simp [v,spike]
  have h2 : read H (r*v) (n,true) = H n (r (n+1)*a) := by simp [v,spike]
  apply s.detects (n,true)
  filter_upwards [(s.out f hA hx).2.2 (n,true),hu (n,true),hx (n,true),
    s.mul (n,true) (r n) (F n a)] with k hk hv hxk he
  rw [s.diagonal,hxk,h1,h2,hv] at hk
  rw [he]
  exact hk

theorem extract (f : s.group F →+ s.group H) :
    ∃ r : Vec, s.Rep (s.coeff f) r ∧ Cross F H r := by
  obtain ⟨r,hA⟩ := s.read_A f
  have hu := s.read_AB f hA
  have hc : Compatible H r := by
    intro n
    simpa using (s.equation f hu n 1).symm
  refine ⟨r,hu,hc,fun n a => ?_⟩
  rw [s.equation f hu, map_mul,hc n]

theorem rep_unique {u : s.Space} {r t : Vec} (h : s.Rep u r) (g : s.Rep u t) : r = t := by
  funext n
  apply s.detects (n,false)
  filter_upwards [h (n,false),g (n,false)] with k hk gk using hk.symm.trans gk

theorem rep_nz {u : s.Space} {r : Vec} (h : s.Rep u r) (g : ∀ i, u i ≠ 0) :
    ∀ n, r n ≠ 0 := by
  intro n hn
  obtain ⟨k,hk⟩ := (h (n,false)).exists
  apply g ((n,false),k)
  simpa [hn,s.zero] using hk

theorem embedding_links (f : s.group F →+ s.group H) (hf : Function.Injective f) : F = H := by
  obtain ⟨r,hr,hc⟩ := s.extract f
  have h := s.rep_nz hr (s.inj_nz f hf)
  funext n
  apply AlgHom.ext
  intro a
  apply s.detects (n,false)
  filter_upwards [s.nz (n,false) _ (h n),s.mul (n,false) (r n) (F n a),
    s.mul (n,false) (r n) (H n a)] with k hn he he'
  rw [hc.2 n a,he'] at he
  exact mul_left_cancel₀ hn he.symm
end Samples
end CoHopf

#print axioms CoHopf.selfCross
#print axioms CoHopf.read_cross
#print axioms CoHopf.Samples.read_A
#print axioms CoHopf.Samples.out
#print axioms CoHopf.Samples.read_AB
#print axioms CoHopf.Samples.equation
#print axioms CoHopf.Samples.extract
#print axioms CoHopf.Samples.rep_unique
#print axioms CoHopf.Samples.rep_nz
#print axioms CoHopf.Samples.embedding_links
