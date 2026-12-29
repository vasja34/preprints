module

public import HiddenDimension.Recover
public import HiddenDimension.Means

@[expose] public section

namespace LastCut
open Finset Atoms FullTable FlagRanks MeasureTheory

attribute [local instance] Draw.field Draw.group Draw.space Draw.finite
variable {n : ℕ}

noncomputable def reading (w : Draw) : Sheet :=
  fun i j => (table w.A w.B w.C i j:ℝ) / w.dim

theorem exact_counts {w : Draw} (h : Exact n w.A w.B w.C) :
    ∃ m : Counts n, Legal 2 m ∧ 2 * ∑ i, ∑ j, m i j = w.dim ∧
    ∀ i j : Fin n, (cell (table w.A w.B w.C) i j:ℝ) = m i j := by
  let m : Counts n := fun i j => (cell (table w.A w.B w.C) i j).toNat
  have eq (i j : Fin n) : cell (table w.A w.B w.C) i j = (m i j : ℤ) :=
    (Int.toNat_of_nonneg (cell_nonnegative h i j)).symm
  have z := total_mass h
  rw [← Fin.sum_univ_eq_sum_range] at z
  simp_rw [← Fin.sum_univ_eq_sum_range] at z
  change 2 * (∑ i : Fin n, ∑ j : Fin n, cell (table w.A w.B w.C) i j) = (w.dim:ℤ) at z
  simp_rw [eq] at z
  exact ⟨m,required m h eq,by exact_mod_cast z,fun i j => by rw [eq,Int.cast_natCast]⟩

theorem divide_cells (m : Cells n) (q : ℝ) :
    height (pad (fun i j => m i j / q)) = height (pad m) / q := by
  have e (i j : Level n) : pad (fun i j => m i j / q) i j = pad m i j / q := by
    cases j using Fin.cases
    · simp [pad_left]
    · cases i using Fin.cases
      · rw [pad_slack,pad_slack,← sum_div,← sum_div,sub_div,mul_div_assoc]
      · rw [pad_inside,pad_inside]
  unfold height jumps
  rw [sub_div,sum_div]
  simp only [e]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem price_draw {w : Draw} (h : Exact n w.A w.B w.C) :
    dyad n * height (pad (data n (reading w))) ≤ if 2^n ≤ w.dim then (1:ℝ) else 0 := by
  obtain ⟨m,l,d,z⟩ := exact_counts h
  obtain ⟨f,u,v⟩ := padded_counts l
  rw [d] at v
  have y := f.price u
  rw [v] at y
  have e : data n (reading w) = fun i j => plain m i j / w.dim := by
    funext i j
    unfold data mass reading plain
    rw [← z]
    unfold cell
    push_cast
    simp only [sub_div]
  have e' : dyad n ≤ (w.dim:ℝ) ↔ 2^n ≤ w.dim := by unfold dyad; exact_mod_cast Iff.rfl
  rw [e,divide_cells,← mul_div_assoc]
  simp only [e'] at y
  have p : 0 < (w.dim:ℝ) := by exact_mod_cast w.pos
  apply (div_le_iff₀ p).mpr
  simpa only [ite_mul,one_mul,zero_mul] using y

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Mean (μ : Measure Ω) (u : Ω → ℝ) (v : ℝ) : Prop where
  int : Integrable u μ
  avg : ∫ i, u i ∂μ = v

theorem Mean.sub {u v : Ω → ℝ} {x y : ℝ} (a : Mean μ u x) (b : Mean μ v y) :
    Mean μ (fun i => u i - v i) (x-y) :=
  ⟨a.int.sub b.int,by rw [integral_sub a.int b.int,a.avg,b.avg]⟩

theorem Mean.scale {u : Ω → ℝ} {x : ℝ} (a : Mean μ u x) (c : ℝ) :
    Mean μ (fun i => c * u i) (c*x) :=
  ⟨a.int.const_mul c,by rw [integral_const_mul,a.avg]⟩

theorem sum_mean {ι : Type} [Fintype ι] {u : ι → Ω → ℝ} {x : ι → ℝ}
    (h : ∀ j, Mean μ (u j) (x j)) :
    Mean μ (fun i => ∑ j, u j i) (∑ j, x j) := by
  have v : ∀ j ∈ univ, Integrable (u j) μ := fun j _ => (h j).int
  exact ⟨integrable_finsetSum _ v,by rw [integral_finsetSum _ v]; exact sum_congr rfl (fun j _ => (h j).avg)⟩

theorem pad_mean {u : Ω → Cells n} {x : Cells n}
    (h : ∀ i j, Mean μ (fun ω => u ω i j) (x i j)) (a b : Level n) :
    Mean μ (fun ω => pad (u ω) a b) (pad x a b) := by
  cases b using Fin.cases
  · simp only [pad_left]
    exact ⟨integrable_zero _ _ _,by simp⟩
  · rename_i j
    cases a using Fin.cases
    · simp only [pad_slack]
      exact ((sum_mean (h j)).scale 2).sub (sum_mean (fun i => h i j))
    · simp only [pad_inside]
      exact h _ _

theorem score_mean {u : Ω → Grid n} {x : Grid n}
    (h : ∀ i j, Mean μ (fun ω => u ω i j) (x i j)) :
    Mean μ (fun ω => height (u ω)) (height x) := by
  have e (j i : Level n) :
      Mean μ (fun ω => if i.val+1 < j.val then u ω i j else 0)
        (if i.val+1 < j.val then x i j else 0) := by
    by_cases v : i.val+1 < j.val
    · simpa only [v,ite_true] using h i j
    · simp only [v,ite_false]
      exact ⟨integrable_zero _ _ _,by simp⟩
  exact (h _ _).sub (sum_mean fun j => sum_mean (e j))

theorem lower_bound [IsProbabilityMeasure μ] {t : Sheet} {run : Ω → Draw} (i : Inputs μ run n)
    (r : ∀ j k, j ≤ n → k ≤ n → Mean μ (fun ω => reading (run ω) j k) (t j k))
    (s : MeasurableSet {ω | 2^n ≤ (run ω).dim}) :
    tariff n t ≤ μ.real {ω | 2^n ≤ (run ω).dim} := by
  have c (a b : Fin n) : Mean μ (fun ω => data n (reading (run ω)) a b) (data n t a b) :=
    ((r a (b+1) (by omega) (by omega)).sub (r (a+1) (b+1) (by omega) (by omega))).sub
      ((r a b (by omega) (by omega)).sub (r (a+1) b (by omega) (by omega)))
  have g := pad_mean (u := fun ω => data n (reading (run ω))) (x := data n t) c
  have h := (score_mean (u := fun ω => pad (data n (reading (run ω)))) g).scale (dyad n)
  rw [tariff,mul_max_of_nonneg _ _ (dyad_pos n).le,mul_zero,← h.avg]
  refine max_le ?_ ENNReal.toReal_nonneg
  rw [← integral_indicator_one s]
  refine integral_mono_ae h.int ((integrable_const (1:ℝ)).indicator s) ?_
  filter_upwards [exact_ae i] with ω a
  have q := price_draw a
  by_cases v : ω ∈ {ω | 2^n ≤ (run ω).dim}
  · rw [Set.indicator_of_mem v]
    rwa [ite_eq_left (show 2^n ≤ (run ω).dim from v)] at q
  · rw [Set.indicator_of_notMem v]
    rwa [ite_eq_right (show ¬2^n ≤ (run ω).dim from v)] at q

end LastCut
