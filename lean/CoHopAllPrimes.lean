import CoHopFinite
/-!
Allocate every prime, including small ones, exactly once. At p use
the longest initial segment of tests of length at most p which works.
No uniformity over infinitely many test pairs is needed.
-/
noncomputable section
open Filter
namespace CoHopf

def first (g : ℕ → RingP) (m : ℕ) := (Finset.range m).image g

theorem first_mem {g : ℕ → RingP} (hg : Function.Surjective g) (x : RingP) :
    ∃ n, ∀ m ≥ n, x ∈ first g m := by
  obtain ⟨k,rfl⟩ := hg x
  exact ⟨k+1,fun m hm => Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hm,rfl⟩⟩

open Classical in
def depth (g : ℕ → RingP) (p : ℕ) :=
  Nat.findGreatest (fun n => Good p (first g n)) p

theorem depth_good (g : ℕ → RingP) (p : ℕ) (hp : p.Prime) :
    Good p (first g (depth g p)) := by
  classical
  exact Nat.findGreatest_spec (P := fun n => Good p (first g n)) (Nat.zero_le p)
    (by simp [first,good_empty p hp])

theorem escape (u : ℕ → ℕ) (hu : Function.Injective u) (n : ℕ) :
    ∀ᶠ k in atTop, n ≤ u k := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ n ih =>
    by_cases hn : ∃ k, u k = n
    · obtain ⟨a,ha⟩ := hn
      filter_upwards [ih,eventually_ne_atTop a] with k hk he
      exact lt_of_le_of_ne hk (fun h => he (hu (h.symm.trans ha.symm)))
    · filter_upwards [ih] with k hk using lt_of_le_of_ne hk (fun h => hn ⟨k,h.symm⟩)

def allocation : Idx ≃ Nat.Primes :=
  (numbering Idx).trans (numbering Nat.Primes).symm

def pr (i : Idx) : ℕ := (allocation i).val
theorem pr_prime (i : Idx) : (pr i).Prime := (allocation i).property
theorem pr_inj : Function.Injective pr :=
  fun _ _ e => allocation.injective (Subtype.ext e)
theorem pr_onto (p : ℕ) (hp : p.Prime) : ∃ i, pr i = p :=
  ⟨allocation.symm ⟨p,hp⟩,congrArg Subtype.val (allocation.apply_symm_apply _)⟩

theorem depth_large (g : ℕ → RingP) (b : Block) (n : ℕ) :
    ∀ᶠ k in atTop, n ≤ depth g (pr (b,k)) := by
  classical
  obtain ⟨N,hN⟩ := finite_tests (first g n)
  have hu : Function.Injective (fun k => pr (b,k)) :=
    fun _ _ e => congrArg Prod.snd (pr_inj e)
  filter_upwards [escape _ hu n,escape _ hu (N+1)] with k hk he
  exact Nat.le_findGreatest (P := fun m => Good (pr (b,k)) (first g m)) hk
    (hN _ he (pr_prime _))

theorem eventually_tested {g : ℕ → RingP} (hg : Function.Surjective g) (b : Block) (x : RingP) :
    ∀ᶠ k in atTop, x ∈ first g (depth g (pr (b,k))) := by
  obtain ⟨n,hn⟩ := first_mem hg x
  filter_upwards [depth_large g b n] with k hk using hn _ hk

def makeSamples (g : ℕ → RingP) (hg : Function.Surjective g) : Samples where
  p := pr
  prime := pr_prime
  inj := pr_inj
  get x i := (depth_good g _ (pr_prime i)).choose x
  zero i := (depth_good g _ (pr_prime i)).choose_spec.zero
  one i := (depth_good g _ (pr_prime i)).choose_spec.one
  sub b x y := by
    filter_upwards [eventually_tested hg b x,eventually_tested hg b y] with k hx hy
    exact (depth_good g _ (pr_prime (b,k))).choose_spec.sub x hx y hy
  mul b x y := by
    filter_upwards [eventually_tested hg b x,eventually_tested hg b y] with k hx hy
    exact (depth_good g _ (pr_prime (b,k))).choose_spec.mul x hx y hy
  nz b x h := by
    filter_upwards [eventually_tested hg b x] with k hx
    exact (depth_good g _ (pr_prime (b,k))).choose_spec.nz x hx h

def samples : Samples := makeSamples (exists_surjective_nat RingP).choose
  (exists_surjective_nat RingP).choose_spec

theorem all_primes (p : ℕ) (hp : p.Prime) : ∃ i, samples.p i = p := pr_onto _ hp

end CoHopf

#print axioms CoHopf.first_mem
#print axioms CoHopf.depth_good
#print axioms CoHopf.escape
#print axioms CoHopf.pr_prime
#print axioms CoHopf.pr_inj
#print axioms CoHopf.pr_onto
#print axioms CoHopf.depth_large
#print axioms CoHopf.eventually_tested
#print axioms CoHopf.all_primes
