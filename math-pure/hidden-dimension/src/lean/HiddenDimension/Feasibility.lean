module

public import HiddenDimension.Minimum

@[expose] public section

namespace LastCut
open Finset Atoms FullTable FlagRanks MeasureTheory

attribute [local instance] Draw.field Draw.group Draw.space Draw.finite

variable {n : ℕ} {t : Sheet}

theorem read_feasible {w : Draw} (h : Exact n w.A w.B w.C) :
    Feasible n (reading w) := by
  have p : (0:ℝ) < w.dim := by exact_mod_cast w.pos
  have m (i j : Fin n) :
      mass (reading w) i j = (cell (table w.A w.B w.C) i j:ℝ) / w.dim := by
    unfold mass reading cell
    push_cast
    simp only [sub_div]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j l b
    simp [reading,table_vanish h i j l b]
  · rw [reading,terminal_column h,div_eq_iff p.ne']
    have z : 2 * (rank (w.C 0):ℝ) = w.dim := by exact_mod_cast central_half h
    linarith
  · intro i j
    rw [m]
    exact div_nonneg (by exact_mod_cast cell_nonnegative h i j) p.le
  · intro j
    have z := col_capacity h j j.isLt
    rw [← Fin.sum_univ_eq_sum_range (fun i => cell (table w.A w.B w.C) i j),
      ← Fin.sum_univ_eq_sum_range (fun i => cell (table w.A w.B w.C) j i)] at z
    simp_rw [m]
    rw [← sum_div,← sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast z) p.le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mean_feasible {u : Ω → Sheet} (h : ∀ᵐ ω ∂μ, Feasible n (u ω))
    (r : ∀ i j, i ≤ n → j ≤ n → Mean μ (fun ω => u ω i j) (t i j)) :
    Feasible n t := by
  have a (i j : Fin n) : Mean μ (fun ω => mass (u ω) i j) (mass t i j) :=
    ((r i (j+1) (by omega) (by omega)).sub (r (i+1) (j+1) (by omega) (by omega))).sub
      ((r i j (by omega) (by omega)).sub (r (i+1) j (by omega) (by omega)))
  refine ⟨?_,?_,?_,?_⟩
  · intro i j l b
    rw [← (r i j b (l.trans b)).avg]
    have z : (fun ω => u ω i j) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [h] with ω f
      exact f.1 i j l b
    rw [integral_congr_ae z]
    simp
  · rw [← (r 0 n (Nat.zero_le n) le_rfl).avg]
    have z : (fun ω => u ω 0 n) =ᵐ[μ] fun _ => 1/2 := by
      filter_upwards [h] with ω f
      exact f.2.1
    rw [integral_congr_ae z]
    simp
  · intro i j
    rw [← (a i j).avg]
    apply integral_nonneg_of_ae
    filter_upwards [h] with ω f
    exact f.2.2.1 _ _
  · intro j
    have col := sum_mean fun i => a i j
    have row := (sum_mean (a j)).scale 2
    rw [← col.avg,← row.avg]
    apply integral_mono_ae col.int row.int
    filter_upwards [h] with ω f
    exact f.2.2.2 j

theorem feasible_iff : Feasible n t ↔ (prices n t).Nonempty := by
  constructor
  · exact fun h => ⟨_,upper_bound h⟩
  · rintro ⟨_,Ω,_,μ,_,run,h,r,_⟩
    exact mean_feasible (u := fun ω => reading (run ω))
      ((exact_ae h).mono fun _ w => read_feasible w) r

theorem row_drop (f : Feasible n t) (i : Fin n) :
    ∑ j, data n t i j = t i n - t (i+1) n := by
  unfold data mass
  rw [Fin.sum_univ_eq_sum_range (fun j => t i (j+1) - t (i+1) (j+1) - (t i j - t (i+1) j)),
    sum_range_sub (fun j => t i j - t (i+1) j),f.1 i 0 (by omega) (by omega),
    f.1 (i+1) 0 (by omega) i.isLt]
  ring

theorem diagonals (f : Feasible n t) (i : Fin n) : data n t i i = t i (i+1) := by
  unfold data mass
  rw [f.1 (i+1) (i+1) le_rfl i.isLt, f.1 i i le_rfl (by omega),
    f.1 (i+1) i (by omega) i.isLt]
  ring

theorem full_sum (f : Feasible n t) {i j : ℕ} (a : i ≤ n) (b : j ≤ n) :
    (∑ k ∈ Ico i n, ∑ l ∈ range j, mass t k l) = t i j := by
  have z (k : ℕ) (p : k ∈ Ico i n) :
      ∑ l ∈ range j, mass t k l = t k j - t (k+1) j := by
    have v := (mem_Ico.mp p).2
    unfold mass
    rw [sum_range_sub (fun l => t k l - t (k+1) l),f.1 k 0 (by omega) (by omega),
      f.1 (k+1) 0 (by omega) v]
    ring
  rw [sum_congr rfl z,sum_Ico_eq_sub _ a,sum_range_sub' (fun k => t k j),
      sum_range_sub' (fun k => t k j),f.1 n j b le_rfl]
  ring


/-- At n+1 levels only terminal singles, adjacent triples and second diagonals occur. -/
noncomputable def contrast (n : ℕ) (t : Sheet) :=
  t n (n+1) - ∑ i : Fin n, (2 * (t (i+1) (n+1) - t (i+2) (n+1)) + t i (i+1) - t i (i+2))

theorem second (f : Feasible (n+1) t) (i : Fin n) :
    jumps (pad (data (n+1) t)) i.succ.succ =
      2 * (t (i+1) (n+1) - t (i+2) (n+1)) + t i (i+1) - t i (i+2) := by
  have z := (from_sheet f).1.split i.succ
  rw [slots,pad_row,pad_inside,show i.succ.castSucc = i.castSucc.succ from rfl,
    pad_inside,row_drop f,diagonals f] at z
  rw [show data (n+1) t i.castSucc i.succ = mass t i.castSucc i.succ from rfl] at z
  simp only [mass,Fin.val_succ,Fin.val_castSucc] at z
  rw [f.1 (i+1) (i+1) le_rfl (by omega)] at z
  linarith

theorem height_contrast (f : Feasible (n+1) t) :
    height (pad (data (n+1) t)) = contrast n t := by
  have z (x : Grid (n+1)) : jumps x (0 : Fin (n+1)).succ = 0 := by
    apply sum_eq_zero
    intro i _
    simp
  have v : ∑ j, jumps (pad (data (n+1) t)) j =
      ∑ i : Fin n, jumps (pad (data (n+1) t)) i.succ.succ := by
    rw [Fin.sum_univ_succ,no_first_jump,zero_add,Fin.sum_univ_succ,z,zero_add]
  unfold height contrast
  rw [v]
  simp_rw [second f]
  have d : Fin.last (n+1) = (Fin.last n).succ := rfl
  rw [d,pad_inside,diagonals f]
  rfl

theorem exact_formula (f : Feasible (n+1) t) :
    IsLeast (prices (n+1) t) ((2:ℝ)^(n+1) * max (contrast n t) 0) := by
  rw [← height_contrast f]
  exact minimum f

end LastCut
