module

public import Borrowing.LevelMaximum

@[expose] public section

/-! Polarization gives the top eigenvalue, including the height-zero case. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {q k : ℕ}

def treePair (q k : ℕ) (u v : ℕ → ℝ) :=
  (u 0*v 0 + ∑ j ∈ range k, (√(children q j)/2) *
    (u j*v (j+1)+u (j+1)*v j)) / √q

theorem tree_diagonal (q k : ℕ) (u : ℕ → ℝ) : treePair q k u u = treeForm q k u := by
  have he (j : ℕ) : (√(children q j)/2) * (u j*u (j+1)+u (j+1)*u j) =
      √(children q j)*u j*u (j+1) := by ring
  simp only [treeForm,treePair,he,sq]

theorem tree_expansion (q k : ℕ) (u v : ℕ → ℝ) (t : ℝ) :
    treeForm q k (fun i => u i + t*v i) =
    treeForm q k u + 2*t*treePair q k u v + t^2*treeForm q k v := by
  have he (j : ℕ) : √(children q j)*(u j+t*v j)*(u (j+1)+t*v (j+1)) =
      √(children q j)*u j*u (j+1) +
      2*t*((√(children q j)/2) * (u j*v (j+1)+u (j+1)*v j)) +
      t^2*(√(children q j)*v j*v (j+1)) := by ring
  simp only [treeForm,treePair,he,sum_add_distrib,← mul_sum]
  ring

theorem tree_rescale (q k : ℕ) (u : ℕ → ℝ) (d : ℝ) :
    treeForm q k (fun i => u i/d) = treeForm q k u / d^2 := by
  have he (j : ℕ) :
      √(children q j)*(u j/d)*(u (j+1)/d) = (√(children q j)*u j*u (j+1))/d^2 := by ring
  simp only [treeForm,he,div_pow]
  simp only [div_eq_mul_inv,← sum_mul]
  ring

theorem tree_unrestricted [NeZero q] (hq : 1 < q) (k : ℕ) (u : ℕ → ℝ) :
    treeForm q k u ≤ treeOpt q k * ∑ i ∈ range (k+1), u i^2 := by
  have h0 : 0 ≤ ∑ i ∈ range (k+1), u i^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases h0.eq_or_lt with h|h
  · have he (i : ℕ) (hi : i ∈ range (k+1)) : u i = 0 :=
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp h.symm i hi)
    have hz : ∑ j ∈ range k, √(children q j)*u j*u (j+1) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [he i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))),mul_zero,zero_mul]
    rw [treeForm,hz,he 0 (mem_range.mpr (Nat.succ_pos _)),← h]
    simp
  let d := √(∑ i ∈ range (k+1), u i^2)
  have hd : d^2 = ∑ i ∈ range (k+1), u i^2 := sq_sqrt h.le
  have hu : ∑ i ∈ range (k+1), (u i / d)^2 = 1 := by
    simp only [div_pow,hd]
    simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ h.ne']
  have hb := level_upper hq (fun i => u i / d) hu
  rwa [tree_rescale,hd,div_le_iff₀ h] at hb

theorem linear_zero {a b : ℝ} (h : ∀ t : ℝ, 2*t*a ≤ t^2*b) : a = 0 := by
  by_contra ha
  have hc : 0 < |b|+1 := by positivity
  have h1 := h (a/(|b|+1))
  field_simp at h1
  nlinarith only [h1,mul_le_mul_of_nonneg_left (le_abs_self b) (sq_nonneg a),
    mul_nonneg (sq_nonneg a) (abs_nonneg b),sq_pos_of_ne_zero ha]

/-- The symmetric tridiagonal eigenvalue equation tested against every vector.
Only entries 0 through k occur in the two finite sums. -/
def treeEigen (q k : ℕ) (a : ℝ) :=
  ∃ u : ℕ → ℝ, ∑ i ∈ range (k+1), u i^2 = 1 ∧
    ∀ v, treePair q k u v = a * ∑ i ∈ range (k+1), u i * v i

theorem largest_tree_eigenvalue [NeZero q] (hq : 1 < q) (k : ℕ) :
    IsGreatest {a | treeEigen q k a} (treeOpt q k) := by
  obtain ⟨u,hu,he⟩ := (level_maximum hq k).1
  constructor
  · refine ⟨u,hu,fun v => ?_⟩
    apply sub_eq_zero.mp
    apply linear_zero (b:=treeOpt q k * ∑ i ∈ range (k+1), v i^2 - treeForm q k v)
    intro t
    have ha (i : ℕ) : (u i + t*v i)^2 = u i^2 + 2*t*(u i*v i)+t^2*v i^2 := by ring
    have hb := tree_unrestricted hq k (fun i => u i + t*v i)
    rw [tree_expansion,he] at hb
    simp only [ha,sum_add_distrib,← mul_sum,hu] at hb
    linarith only [hb]
  · rintro a ⟨v,hv,hm⟩
    have hb := hm v
    simp only [tree_diagonal,← sq,hv,mul_one] at hb
    exact hb ▸ level_upper hq v hv

end Borrowing
