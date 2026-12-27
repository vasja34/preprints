module

public import FieldView.Rank

@[expose] public section

/-! A decreasing score grid is read by cumulative masses. Its first index is
the empty cut. The last one is the entire mark. A gap weight is charged only
once, for the mass that crosses it. -/
namespace FieldView
noncomputable section
open Finset

def jump (p : ℕ → ℝ) (i : ℕ) := p (i+1) - p i

structure Tail (n : ℕ) (p : ℕ → ℝ) (b : ℝ) : Prop where
  start : p 0 = 0
  finish : p n = b
  grows : ∀ i < n, 0 ≤ jump p i

structure Reports (n : ℕ) (p u v : ℕ → ℝ) : Prop where
  mass : Tail n p 1
  left : Tail n u (1/2)
  right : Tail n v (1/2)
  subleft : ∀ i < n, jump u i ≤ jump p i
  subright : ∀ i < n, jump v i ≤ jump p i
  joint : ∀ i ≤ n, u i + v i ≤ p i

def repair (p u v : ℕ → ℝ) (i : ℕ) := (p i + u i - v i)/2

def charge (n : ℕ) (g u a : ℕ → ℝ) :=
  ∑ i ∈ range n, g i * |a i - u i|

def area (n : ℕ) (g p u v : ℕ → ℝ) :=
  ∑ i ∈ range n, g i * (p i - u i - v i)

structure Feasible (n : ℕ) (p a b : ℕ → ℝ) : Prop where
  first : Tail n a (1/2)
  second : Tail n b (1/2)
  together : ∀ i ≤ n, a i + b i = p i

variable {n : ℕ} {p u v g : ℕ → ℝ}

theorem from_marks {E : Type*} [Lattice E] [BoundedOrder E]
    (r : Rank E) (A B : E) (X : ℕ → E)
    (a : r.d A = 1/2) (b : r.d B = 1/2) (ab : A ⊓ B = ⊥)
    (z : X 0 = ⊥) (t : X n = ⊤) (nest : ∀ i < n, X i ≤ X (i+1)) :
    Reports n (fun i => r.d (X i)) (fun i => r.d (X i ⊓ A)) (fun i => r.d (X i ⊓ B)) := by
  refine ⟨⟨by simp [z,r.zero],by simp [t,r.one],?_⟩,
    ⟨by simp [z,r.zero],by simp [t,a],?_⟩,⟨by simp [z,r.zero],by simp [t,b],?_⟩,
    fun i hi => (increment r A (nest i hi)).2,fun i hi => (increment r B (nest i hi)).2,?_⟩
  · exact fun i hi => sub_nonneg.mpr (r.mono (nest i hi))
  · exact fun i hi => (increment r A (nest i hi)).1
  · exact fun i hi => (increment r B (nest i hi)).1
  · intro i _
    have h := missing_pos r A B (X i) ab
    unfold missing at h
    linarith

theorem repair_exists (h : Reports n p u v) :
    Feasible n p (repair p u v) (repair p v u) := by
  have step {i : ℕ} (hi : i < n) :
      0 ≤ jump (repair p u v) i ∧ 0 ≤ jump (repair p v u) i := by
    have m := h.subleft i hi
    have m' := h.subright i hi
    have e := h.left.grows i hi
    have e' := h.right.grows i hi
    unfold jump at *
    unfold repair
    constructor <;> linarith
  refine ⟨⟨?_,?_,fun _ hi => (step hi).1⟩,⟨?_,?_,fun _ hi => (step hi).2⟩,?_⟩
  · simp [repair,h.mass.start,h.left.start,h.right.start]
  · unfold repair
    rw [h.mass.finish,h.left.finish,h.right.finish]
    norm_num
  · simp [repair,h.mass.start,h.left.start,h.right.start]
  · unfold repair
    rw [h.mass.finish,h.left.finish,h.right.finish]
    norm_num
  · intro _ _
    unfold repair
    ring

theorem charge_lower {a b : ℕ → ℝ} (h : Feasible n p a b)
    (hg : ∀ i < n, 0 ≤ g i) :
    area n g p u v ≤ charge n g u a + charge n g v b := by
  unfold area charge
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have le := mem_range.mp hi
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hg i le)
  linarith [h.together i le.le, le_abs_self (a i - u i), le_abs_self (b i - v i)]

theorem exact_charge (h : Reports n p u v) :
    charge n g u (repair p u v) + charge n g v (repair p v u) = area n g p u v := by
  unfold charge area
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have m := h.joint i (mem_range.mp hi).le
  unfold repair
  rw [abs_of_nonneg (show 0 ≤ (p i + u i - v i)/2 - u i by linarith),
    abs_of_nonneg (show 0 ≤ (p i + v i - u i)/2 - v i by linarith)]
  ring

theorem best_repair (h : Reports n p u v) (hg : ∀ i < n, 0 ≤ g i) :
    (∃ a b, Feasible n p a b ∧ charge n g u a + charge n g v b = area n g p u v) ∧
    ∀ a b, Feasible n p a b → area n g p u v ≤ charge n g u a + charge n g v b :=
  ⟨⟨_,_,repair_exists h,exact_charge h⟩, fun _ _ h' => charge_lower h' hg⟩

end
end FieldView
