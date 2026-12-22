module

public import Borrowing.Levels

@[expose] public section

/-! Level energies reduce the quadratic optimization to k+1 real coordinates. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n q k : ℕ}

def treeForm (q k : ℕ) (z : ℕ → ℝ) :=
  (z 0 ^ 2 + ∑ j ∈ range k, √(children q j) * z j * z (j+1)) / √q

def levelRadius (q : ℕ) (u : ℕ → ℝ) (j : ℕ) :=
  √(∑ i ∈ treeLevel q j, u i ^ 2)

theorem level_radius_sq (q : ℕ) (u : ℕ → ℝ) (j : ℕ) :
    (levelRadius q u j)^2 = ∑ i ∈ treeLevel q j, u i ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem unit_range (w : Catalyst n) : ∑ i ∈ range n, extended w i ^ 2 = 1 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => extended w i ^ 2)]
  simpa only [extended_at] using w.unit

theorem level_radius_unit (hq : 1 < q) (w : Catalyst (q^k)) :
    ∑ j ∈ range (k+1), (levelRadius q (extended w) j)^2 = 1 := by
  refine Eq.trans ?_ (unit_range w)
  rw [sum_range_succ',sum_levels hq]
  simp only [level_radius_sq,show treeLevel q 0 = range 1 from rfl,sum_range_one,add_comm]

theorem raw_to_levels (hq : 1 < q) (k : ℕ) (u : ℕ → ℝ) :
    rawCopy q (q^k) u ≤ treeForm q k (levelRadius q u) := by
  rw [rawCopy,sum_levels hq,treeForm,level_radius_sq]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply add_le_add
  · simp [treeLevel,sq]
  apply sum_le_sum
  intro j _
  have h := le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq (treeLevel q (j+1)) u
    (fun i => u (i/q)))
  rw [sum_parent_level hq (fun i => u i^2),sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _),
    sqrt_mul (Nat.cast_nonneg _)] at h
  rw [mul_comm (_ * _)]
  exact h

theorem tree_abs (q k : ℕ) (z : ℕ → ℝ) :
    treeForm q k z ≤ treeForm q k (fun j => |z j|) := by
  rw [treeForm,treeForm,sq_abs]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]

def levelList (q : ℕ) (z : ℕ → ℝ) (i : ℕ) :=
  z (depth q i) / √(treeLevel q (depth q i)).card

theorem radial_at {i j : ℕ} (z : ℕ → ℝ) (hi : i ∈ treeLevel q j) :
    levelList q z i = z j / √(treeLevel q j).card := by
  rw [levelList,depth_level hi]

theorem radial_root (q : ℕ) (z : ℕ → ℝ) : levelList q z 0 = z 0 := by
  simp [levelList,depth,treeLevel]

theorem radial_mass (hq : 1 < q) (z : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ treeLevel q j, levelList q z i ^ 2 = z j ^ 2 := by
  have he (i) (hi : i ∈ treeLevel q j) :
      levelList q z i ^ 2 = (z j / √(treeLevel q j).card)^2 := by rw [radial_at z hi]
  have hp : 0 < ((treeLevel q j).card:ℝ) := by exact_mod_cast size_pos hq j
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,div_pow,sq_sqrt hp.le]
  field_simp

theorem radial_unit (hq : 1 < q) (z : ℕ → ℝ) (h : ∑ j ∈ range (k+1), z j^2 = 1) :
    ∑ i : Fin (q^k), levelList q z i ^ 2 = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => levelList q z i ^ 2),sum_levels hq,radial_root]
  simp_rw [radial_mass hq]
  rwa [sum_range_succ',add_comm] at h

theorem radial_edge (hq : 1 < q) (z : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ treeLevel q (j+1), levelList q z i * levelList q z (i/q) =
      √(children q j) * z j * z (j+1) := by
  have he (i) (hi : i ∈ treeLevel q (j+1)) :
      levelList q z i * levelList q z (i/q) =
      (z (j+1)/√(treeLevel q (j+1)).card) * (z j/√(treeLevel q j).card) := by
    rw [radial_at z hi,radial_at z (parent_level hq hi)]
  have hp : 0 < ((treeLevel q j).card:ℝ) := by exact_mod_cast size_pos hq j
  have hc : 0 < (children q j:ℝ) := by
    exact_mod_cast (by unfold children; split <;> omega : 0 < children q j)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,child_count hq,Nat.cast_mul,sqrt_mul hp.le]
  field_simp
  rw [sq_sqrt hp.le,sq_sqrt hc.le]
  ring

theorem radial_form (hq : 1 < q) (k : ℕ) (z : ℕ → ℝ) :
    rawCopy q (q^k) (levelList q z) = treeForm q k z := by
  rw [rawCopy,sum_levels hq,treeForm,Nat.zero_div,radial_root]
  simp_rw [radial_edge hq,sq]

end Borrowing
