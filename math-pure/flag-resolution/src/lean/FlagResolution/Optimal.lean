module

public import FlagResolution.Quantiles

/-! # The optimal coefficient and the characterization of every efficient sequence -/

@[expose] public section
noncomputable section
namespace FlagResolution.Design
open Filter Topology Real

def values (n : ℕ) := {z | ∃ v, Mesh v n ∧ z = bill Q v n}
def best (n : ℕ) := sInf (values n)

theorem cost_nonneg {v : ℕ → ℝ} {n : ℕ} (h : Mesh v n) : 0 ≤ bill Q v n := by
  unfold bill
  exact add_nonneg (Finset.sum_nonneg fun i hi =>
    (Build.positive_cost (h.nn (Finset.mem_range.mp hi).le)
      (h.inc i (Finset.mem_range.mp hi))).le) (gaussian_nn _)

theorem best_le {v : ℕ → ℝ} {n : ℕ} (h : Mesh v n) : best n ≤ bill Q v n := by
  have b : BddBelow (values n) := by
    refine ⟨0,?_⟩
    rintro x ⟨u,g,rfl⟩
    exact cost_nonneg g
  exact csInf_le b ⟨_,h,rfl⟩

theorem lower (n : ℕ) : I^2-residue n ≤ size n*best n := by
  have b := size_pos n
  rw [mul_comm,← div_le_iff₀ b]
  apply le_csInf (show (values n).Nonempty from ⟨_,_,regular n,rfl⟩)
  rintro x ⟨v,g,rfl⟩
  rw [div_le_iff₀ b]
  linarith [(stability g).1,dispersion_nn v n]

theorem upper (n : ℕ) : size n*bill Q (equal n) n ≤ I^2+residue n := by
  have f := (stability (regular n)).2
  rw [equal_variance] at f
  linarith

theorem finite_bounds (n : ℕ) :
    I^2/4 ≤ size n*best n ∧ size n*best n ≤ size n*bill Q (equal n) n ∧
    size n*bill Q (equal n) n ≤ 9/4*I^2 := by
  refine ⟨?_,mul_le_mul_of_nonneg_left (best_le (regular n)) (size_pos n).le,?_⟩
  · rw [mul_comm,← div_le_iff₀ (size_pos n)]
    apply le_csInf (show (values n).Nonempty from ⟨_,_,regular n,rfl⟩)
    rintro x ⟨v,g,rfl⟩
    rw [div_le_iff₀ (size_pos n)]
    linarith [(cauchy g).1]
  · have e := (cauchy (regular n)).2
    rw [equal_variance] at e
    linarith

theorem size_limit : Tendsto size atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

theorem res_limit : Tendsto residue atTop (𝓝 0) := by
  have w := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right atTop 1 size_limit)
  have z := (size_limit.const_div_atTop 1).const_add 1
  have f := (w.mul z).const_mul (1176*I^2)
  rw [zero_mul,mul_zero] at f
  apply f.congr'
  filter_upwards with n
  change 1176*I^2*(log (size n+1)/(size n+1)*(1+1/size n)) = _
  have h := size_pos n
  unfold residue
  field_simp

theorem exact_limit :
    Tendsto (fun n => size n * best n) atTop (𝓝 (I^2)) := by
  have u := res_limit.const_sub (I^2)
  have t := res_limit.const_add (I^2)
  rw [sub_zero] at u
  rw [add_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le u t lower
    (fun n => (finite_bounds n).2.1.trans (upper n))

theorem gamma_limit : Tendsto (fun n => size n * best n) atTop
    (𝓝 (2 * Real.Gamma (3/4)^2 / √(2*π))) := calibration_square ▸ exact_limit

theorem stable_iff {v : ℕ → ℕ → ℝ} (h : ∀ n, Mesh (v n) n) :
    Tendsto (fun n => size n * bill Q (v n) n) atTop (𝓝 (I^2)) ↔
      Tendsto (fun n => dispersion (v n) n) atTop (𝓝 0) := by
  rw [← tendsto_sub_nhds_zero_iff]
  constructor
  · intro u
    have t := (u.add res_limit).const_mul 8
    rw [add_zero,mul_zero] at t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun n => dispersion_nn _ n)
    intro n
    linarith [(stability (h n)).1]
  · intro u
    have b := res_limit.neg
    have t := (u.const_mul 3).add res_limit
    rw [neg_zero] at b
    rw [mul_zero,add_zero] at t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le b t
    · intro n
      linarith [(stability (h n)).1,dispersion_nn (v n) n]
    exact fun n => (stability (h n)).2

theorem equal_limit : Tendsto (fun n => size n * bill Q (equal n) n) atTop (𝓝 (I^2)) := by
  rw [stable_iff regular]
  simp only [equal_variance]
  exact tendsto_const_nhds

end FlagResolution.Design
