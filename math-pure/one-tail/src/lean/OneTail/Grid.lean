module

public import OneTail.Ledger
public import OneTail.Witness

@[expose] public section
noncomputable section
namespace OneTail

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

variable {ι : Type*}

/-- A single comparison cell and the exact cut on the unrounded axis. -/
theorem lower_cell (W F : L) (s : Finset ι) (A D : ι → L) (e : ι → ℝ)
    (w u : ℝ) (flat : val (W ⊓ F) = w*u)
    (active : ∀ i ∈ s, W ⊓ F ≤ D i)
    (price : ∀ i ∈ s, loss (D i) (A i) ≤ e i) :
    w*u - (∑ i ∈ s, e i) ≤ val (W ⊓ (⨅ i ∈ s, A i)) := by
  have c := many (W ⊓ F) s A
  have v : (∑ i ∈ s, loss (W ⊓ F) (A i)) ≤ ∑ i ∈ s, e i :=
    Finset.sum_le_sum (fun i hi => (shrink _ _ _ (active i hi)).trans (price i hi))
  have h := strict.monotone
    (inf_le_inf_right (⨅ i ∈ s, A i) (inf_le_left : W ⊓ F ≤ W))
  linarith

theorem join_bound (s : Finset ι) (A : ι → L) :
    val (⨆ i ∈ s, A i) ≤ ∑ i ∈ s, val (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CompleteRankLattice.val_bot]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.iSup_insert]
    have h := val_sup_add_val_inf (A i) (⨆ j ∈ s, A j)
    have k := strict.monotone (bot_le : ⊥ ≤ A i ⊓ (⨆ j ∈ s, A j))
    simp only [CompleteRankLattice.val_bot] at k
    linarith

/-- Projected actual cuts are measured by their common kernel. -/
theorem upper_cell (J : L) (s : Finset ι) (A D proj : ι → L) (e : ι → ℝ)
    (w u : ℝ) (flat : ∑ i ∈ s, loss (D i) J = w*u)
    (kernel : ∀ i ∈ s, val (proj i) = loss (A i) J)
    (price : ∀ i ∈ s, loss (A i) (D i) ≤ e i) :
    val (⨆ i ∈ s, proj i) ≤ w*u + ∑ i ∈ s, e i := by
  refine (join_bound s proj).trans ?_
  rw [←flat, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [kernel i hi]
  linarith [directed_triangle (A i) (D i) J,price i hi]

/-- Down on the preceding bin dominates up on the next one. -/
theorem rounding (n : ℕ) (lo hi : ℕ → ℝ)
    (first : hi 0 ≤ 1) (last : ∀ j, 0 ≤ lo j)
    (cross : ∀ j < n, hi (j+1) ≤ lo j) :
    ∑ j ∈ Finset.range n, (hi j-lo j) ≤ 1 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ]
    have a : ∑ j ∈ Finset.range m, (hi j-lo j) ≤
        ∑ j ∈ Finset.range m, (hi j-hi (j+1)) :=
      Finset.sum_le_sum (fun j hj => sub_le_sub_left
        (cross j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) _)
    linarith [Finset.sum_range_sub' hi m,last m]

/-- Each output coordinate of each cell incurs one and the same error bound. -/
theorem uniform {κ : Type*} (cells : Finset ι) (axes : Finset κ)
    (realized model : ι → κ → ℝ) (E : ℝ) (nz : 0 < (axes.card : ℝ))
    (cap : ∀ i ∈ cells, ∀ j ∈ axes, realized i j - model i j ≤ E) :
    ((∑ i ∈ cells, ∑ j ∈ axes, realized i j) -
      (∑ i ∈ cells, ∑ j ∈ axes, model i j)) / axes.card ≤ cells.card*E := by
  rw [div_le_iff₀ nz]
  have h := Finset.sum_le_sum (s:=cells) (fun i hi => Finset.sum_le_sum (cap i hi))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  linarith

theorem estimate (r m low high a b E mesh : ℝ) (l : low ≤ r) (h : r ≤ high)
    (left : a ≤ m) (right : m ≤ b) (lo : a-low ≤ E) (hi : high-b ≤ E)
    (gap : b-a ≤ mesh) : |r-m| ≤ mesh + E := by
  rw [abs_le]
  constructor <;> linarith

theorem arithmetic (r t a b E : ℝ) (q : |r-a| ≤ E) (p : |t-b| ≤ E) :
    |(r-t)-(a-b)| ≤ 2*E := by
  rw [abs_le] at *
  constructor <;> linarith

end OneTail
