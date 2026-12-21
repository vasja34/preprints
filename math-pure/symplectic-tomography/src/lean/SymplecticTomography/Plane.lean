import SymplecticTomography.Marked
import SymplecticTomography.Chart

/-! The two-sign puzzle and the loss of uniform stability at a boundary. -/
noncomputable section
open Matrix Set Real Filter Topology

namespace SymplecticTomography.Plane

abbrev I := Fin 1
abbrev x : Phase I := .inl 0
abbrev y : Phase I := .inr 0

def sample (b : ℝ) : Form I := assemble 1 (b • 1)

theorem sample_mem (b : ℝ) : sample b ∈ model I :=
  assemble_model PosDef.one (by rw [transpose_smul,transpose_one])

@[simp] theorem first (b : ℝ) : sample b x x = 1 := by simp [sample,assemble,x]
@[simp] theorem cross (b : ℝ) : sample b x y = b := by simp [sample,assemble,x,y]
@[simp] theorem second (b : ℝ) : sample b y y = 1 + b^2 := by
  simp [sample,assemble,y,sq]

theorem area {G : Form I} (hg : G ∈ model I) :
    G x x * G y y - (G x y)^2 = 1 := by
  have he := congrArg (fun T : Form I => T x y) (model_iff.mp hg).2
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    J,x,y,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    Matrix.zero_apply,Matrix.neg_apply] at he
  norm_num [x,y,Phase,I] at he ⊢
  nlinarith

theorem one_decode {G : Form I} (hg : G ∈ model I) :
    let r := corr (axis x) (axis y) G
    G y y = 1/(G x x * (1-r^2)) ∧ G x y = r/√(1-r^2) := by
  let a := G x x
  let b := G x y
  let c := G y y
  have ha : 0 < a := hg.1.diag_pos
  have hc : 0 < c := hg.1.diag_pos
  have hd : a*c - b^2 = 1 := area hg
  let r := b / (√a * √c)
  have he : 1-r^2 = 1/(a*c) := by
    rw [show r = _ from rfl,div_pow,mul_pow,sq_sqrt ha.le,sq_sqrt hc.le]
    field_simp
    linarith
  simp only [axis_corr]
  change c = 1 / (a*(1-r^2)) ∧ b = r / √(1-r^2)
  rw [he, one_div (a*c),Real.sqrt_inv,Real.sqrt_mul ha.le]
  unfold r
  constructor <;> field_simp

theorem sample_corr (b : ℝ) :
    corr (axis x) (axis y) (sample b) = b / √(1 + b^2) := by rw [axis_corr,cross,first,second,sqrt_one,one_mul]

theorem sample_rank (b : ℝ) :
    axisMeet x y (sample b) = (π/2 + arctan b) / (2*π) := by
  have h₁ := arctan_lt_pi_div_two b
  have h₂ := neg_pi_div_two_lt_arctan b
  rw [Mixed.axis_sector, sample_corr, ← sin_arctan, ← cos_pi_div_two_sub, sector,
    arccos_cos (by linarith) (by linarith)]
  ring

theorem sign_example :
    sample 1 ≠ sample (-1) ∧
    energy (axis x) (sample 1) = 1 ∧ energy (axis x) (sample (-1)) = 1 ∧
    energy (axis y) (sample 1) = 2 ∧ energy (axis y) (sample (-1)) = 2 ∧
    energy (axis x + axis y) (sample 1) = 5 ∧ energy (axis x + axis y) (sample (-1)) = 1 ∧
    axisMeet x y (sample 1) = 3/8 ∧ axisMeet x y (sample (-1)) = 1/8 := by
  have hn : sample 1 ≠ sample (-1) := by
    intro h
    have he := congrArg (fun T : Form I => T x y) h
    norm_num at he
  have hp := Real.pi_pos
  simp only [hn,ne_eq,not_false_eq_true,energy_add (symmetric (sample_mem _).1),energy_axis,
    pair_axis,first,cross,second,sample_rank,arctan_neg,arctan_one]
  norm_num [hn]
  constructor <;> field_simp <;> ring

theorem near_parallel :
    Tendsto (fun b : ℝ => axisMeet x y (sample b)) atTop (𝓝 (1/2)) := by
  simp only [sample_rank]
  have ht : Tendsto arctan atTop (𝓝 (π/2)) := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h := (ht.const_add (π/2)).div_const (2*π)
  have hp := Real.pi_pos
  rwa [show (π/2 + π/2) / (2*π) = 1/2 by field_simp; ring] at h

/-- Rank differences can be arbitrarily small and the corresponding entry
difference arbitrarily large even with the first length fixed. -/
theorem boundary {δ : ℝ} (hd : 0 < δ) (R : ℝ) :
    ∃ G ∈ model I, ∃ H ∈ model I,
      readRank (.cut (axis x)) G = readRank (.cut (axis x)) H ∧
      |axisMeet x y G - axisMeet x y H| < δ ∧ R < H y y - G y y := by
  have hz := (near_parallel.sub (near_parallel.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_id))).abs
  rw [sub_self,abs_zero] at hz
  obtain ⟨b,hb,hr,hp⟩ := ((hz.eventually (gt_mem_nhds hd)).and
    ((eventually_gt_atTop R).and (eventually_gt_atTop 0))).exists
  refine ⟨sample b,sample_mem _,sample (b+1),sample_mem _,?_,hb,?_⟩
  · simp [readRank]
  · rw [second,second]
    nlinarith

end SymplecticTomography.Plane
