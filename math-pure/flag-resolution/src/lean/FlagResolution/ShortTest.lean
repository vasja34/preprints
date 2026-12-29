module

public import FlagResolution.Ladder

/-! # How errors in the short list enter the bound on mean reciprocal dimension -/

@[expose] public section
noncomputable section
namespace FlagResolution.Ladder
open Finset

variable {v : ℕ → ℝ} {n : ℕ} {q : ℝ → ℝ} {R : Query → ℝ} {ε δ : ℝ}

theorem rearrange (R : Query → ℝ) (v : ℕ → ℝ) (n : ℕ) :
    check R v n = R (.AB 0 0) +
    (∑ i ∈ range n, (slack R (v i) + R (corner (v i) (v (i+1))))) +
    (slack R (v n) + R (.C (v n))) := by
  unfold check step
  rw [sum_add_distrib,sum_add_distrib]
  have u := sum_range_sub (fun i => slack R (v i)) n
  rw [sum_sub_distrib] at u
  linarith

theorem corner_value (symm : ∀ x, q (-x) = 1 - q x) {a b : ℝ} (l : 0 ≤ a) (h : a < b) :
    flat q (corner a b) = cost q a b := by
  have e : inside a (-b) (-b) := ⟨by linarith,by linarith,by linarith⟩
  rw [corner,flat,ite_eq_left e,symm b,show -(a + -b + -b) = 2*b-a by ring,cost]
  ring

theorem panel_estimates (symm : ∀ x, q (-x) = 1 - q x) {x : ℝ}
    (h : Close R (flat q) δ (panel x)) :
    slack R x ≤ 6*δ ∧ slack R x + R (.C x) ≤ q x + 5*δ := by
  have c := (abs_le.mp (h (.C x) (by simp [panel]))).1
  have a := (abs_le.mp (h (.A (-x)) (by simp [panel]))).1
  have b := (abs_le.mp (h (.B (-x)) (by simp [panel]))).1
  have u := (abs_le.mp (h (.CA x (-x)) (by simp [panel]))).2
  have t := (abs_le.mp (h (.CB x (-x)) (by simp [panel]))).2
  simp [flat,pair,symm x] at c a b u t
  unfold slack
  constructor <;> linarith

theorem estimate (g : Mesh v n) (symm : ∀ x, q (-x) = 1 - q x)
    (ab : R (.AB 0 0) ≤ δ)
    (p : ∀ i ≤ n, Close R (flat q) δ (panel (v i)))
    (t : ∀ i < n, R (corner (v i) (v (i+1))) ≤ flat q (corner (v i) (v (i+1))) + ε) :
    check R v n ≤ bill q v n + 6*((n:ℝ)+1)*δ + n*ε := by
  rw [rearrange,bill]
  have u : ∑ i ∈ range n, (slack R (v i) + R (corner (v i) (v (i+1)))) ≤
      ∑ i ∈ range n, (cost q (v i) (v (i+1)) + (6*δ+ε)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    have z := t i h
    rw [corner_value symm (g.nn h.le) (g.inc i h)] at z
    linarith [(panel_estimates symm (p i h.le)).1]
  conv_rhs at u => rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith [(panel_estimates symm (p n le_rfl)).2]

theorem robust (g : Mesh v n) (symm : ∀ x, q (-x) = 1 - q x) {P : Law}
    (fit : Close P.mean (flat q) δ (tests v n)) :
    P.invDim ≤ bill q v n + (7*(n:ℝ)+6)*δ := by
  have u := (abs_le.mp (fit (.AB 0 0) (Set.mem_insert _ _))).2
  simp [flat,pair] at u
  have b (i : ℕ) (h : i ≤ n) : Close P.mean (flat q) δ (panel (v i)) :=
    fit.subset fun _ hi => Set.mem_insert_of_mem _ (Or.inl
      (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hi⟩⟩))
  have t (i : ℕ) (h : i < n) :
      P.mean (corner (v i) (v (i+1))) ≤ flat q (corner (v i) (v (i+1))) + δ := by
    have w := (abs_le.mp (fit (corner (v i) (v (i+1)))
      (Set.mem_insert_of_mem _ (Or.inr ⟨i,h,rfl⟩)))).2
    linarith
  exact (master P v n g.start).trans ((estimate g symm u b t).trans (by linarith))

theorem exact_bound (g : Mesh v n) (symm : ∀ x, q (-x) = 1 - q x) {P : Law}
    (fit : ∀ i ∈ tests v n, P.mean i = flat q i) : P.invDim ≤ bill q v n := by
  have x : Close P.mean (flat q) 0 (tests v n) := by
    intro i hi
    rw [fit i hi,sub_self,abs_zero]
  simpa using robust g symm x

theorem levels {s : Set ℝ} (sub : ∀ i ≤ n, v i ∈ s) (z : 0 ∈ s)
    (neg : ∀ x ∈ s, -x ∈ s) {i : Query} (hi : i ∈ tests v n) : i.onSet s := by
  rcases Set.mem_insert_iff.mp hi with rfl | t
  · exact ⟨z,z⟩
  rcases t with h | ⟨j,h,rfl⟩
  · simp only [Set.mem_iUnion,panel,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    obtain ⟨j,b,l⟩ := h
    have c := sub j (Nat.le_of_lt_succ (mem_range.mp b))
    have a := neg _ c
    rcases l with rfl | rfl | rfl | rfl | rfl
    · exact c
    · exact a
    · exact a
    · exact ⟨c,a⟩
    · exact ⟨c,a⟩
  exact ⟨sub _ h.le,neg _ (sub _ h),neg _ (sub _ h)⟩

end FlagResolution.Ladder
