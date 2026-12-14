import CoHopNames
/-!
Finite dependence on tree bits. The windows here are uniform in the
input tree. Even an entire infinite vector in the profinite product
can have such a window.
-/
noncomputable section
open MvPolynomial Filter
namespace CoHopf

def Coincide (S : Finset Word) (T U : Tree) : Prop :=
  ∀ w ∈ S, T w ↔ U w

def Window {α : Type*} (x : Tree → α) : Prop :=
  ∃ S : Finset Word, ∀ T U, Coincide S T U → x T = x U

theorem Window.pair {A B C' : Type*} {x : Tree → A} {y : Tree → B}
    (hx : Window x) (hy : Window y) (f : A → B → C') : Window (fun T => f (x T) (y T)) := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  refine ⟨s ∪ t, fun T U h => ?_⟩
  change f (x T) (y T) = f (x U) (y U)
  rw [hs T U (fun w hw => h w (Finset.mem_union_left _ hw)),
      ht T U (fun w hw => h w (Finset.mem_union_right _ hw))]

def repeatWords (n : ℕ) : Word := ((numbering (Word × ℕ)).symm n).1

theorem repeat_high (w : Word) (k : ℕ) : ∃ n ≥ k, repeatWords n = w := by
  let f := fun m : ℕ => numbering (Word × ℕ) (w,m)
  have hi : Function.Injective f :=
    fun _ _ e => congrArg Prod.snd ((numbering (Word × ℕ)).injective e)
  obtain ⟨m,hm⟩ := (escape f hi k).exists
  exact ⟨f m,hm,by simp [repeatWords,f]⟩

open Classical in
def mark (T : Tree) (n : ℕ) : ℚ := if T (repeatWords n) then 1 else 0

def links (T : Tree) := parent T (mark T)

theorem mark_inj : Function.Injective mark := by
  intro T U he
  funext w
  obtain ⟨n,_,hn⟩ := repeat_high w 0
  have h := congrFun he n
  by_cases ht : T w <;> by_cases hu : U w <;> simp_all [mark,hn]

theorem replace_window (j : Label) (n : ℕ) :
    Window (fun T => replace T (mark T) n j) := by
  classical
  cases j with
  | none =>
    refine ⟨{repeatWords n},fun T U h => ?_⟩
    simp only [replace,mark,propext (h (repeatWords n) (Finset.mem_singleton_self _))]
  | some w =>
    refine ⟨{w},fun T U h => ?_⟩
    simp only [replace,propext (h w (Finset.mem_singleton_self _))]

theorem poly_window (n : ℕ) (a : RingP) : Window (fun T => links T n a) := by
  induction a using MvPolynomial.induction_on with
  | C a => exact ⟨∅,fun T U _ => by simp [links,parent,bind₁_C_right]⟩
  | add a b ha hb =>
    simp only [map_add]
    exact ha.pair hb (· + ·)
  | mul_X a j ha =>
    have ht : Window (fun T => links T n (X j)) := by
      simpa [links,parent,bind₁_X_right] using replace_window j n
    simp only [map_mul]
    exact ha.pair ht (· * ·)

theorem poly_range (q : Vec) (m : ℕ) : ∃ S : Finset Word, ∀ T U, Coincide S T U →
    ∀ n < m, links T n (q (n+1)) = links U n (q (n+1)) := by
  induction m with
  | zero => exact ⟨∅,fun _ _ _ n hn => by omega⟩
  | succ m ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := poly_window m (q (m+1))
    refine ⟨s ∪ t,fun T U h n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | rfl
    · exact hs T U (fun w hw => h w (Finset.mem_union_left _ hw)) _ hl
    · exact ht T U (fun w hw => h w (Finset.mem_union_right _ hw))

namespace Samples
variable (s : Samples)

theorem lift_window (q : Vec) (hq : Bounded q) : Window (fun T => s.lift (links T) q) := by
  obtain ⟨m,hm⟩ := hq
  obtain ⟨S,hS⟩ := poly_range q m
  refine ⟨S,fun T U h => ?_⟩
  funext i
  have he : links T i.1.1 (q (i.1.1+1)) = links U i.1.1 (q (i.1.1+1)) := by
    by_cases hn : i.1.1 < m
    · exact hS T U h i.1.1 hn
    · rw [hm _ (by omega),map_zero,map_zero]
  simp only [lift,read,he]

theorem name_window (x : s.Names) : Window (fun T => s.name (links T) x) := by
  obtain ⟨S,hS⟩ := s.lift_window _ x.2.property
  exact ⟨S, fun T U h => congrArg (x.1.val + ·) (hS T U h)⟩
end Samples
end CoHopf

#print axioms CoHopf.Window.pair
#print axioms CoHopf.repeat_high
#print axioms CoHopf.mark_inj
#print axioms CoHopf.replace_window
#print axioms CoHopf.poly_window
#print axioms CoHopf.poly_range
#print axioms CoHopf.Samples.lift_window
#print axioms CoHopf.Samples.name_window
