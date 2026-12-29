module

public import FlagResolution.Lottery

/-! # Uniform integrated loss of a mixture of resolutions -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Finset

variable (K : Type) [Field K] (u n : ℕ)

def allowance (u n : ℕ) := ((n:ℝ)+1)⁻¹ * (prefactor (resolution u)*areaSum n)

theorem allowance_pos : 0 < allowance u n := by
  have h : 0 < areaSum n := by unfold areaSum; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  exact mul_pos (by positivity) (mul_pos (pre_pos (by unfold resolution; omega)) h)

theorem average_gap (q : Query) :
    (blend K u n).mean q - flat Q q = ((n:ℝ)+1)⁻¹ *
      ∑ i ∈ range (n+1), ((sampler K (resolution_pos (u+i))).mean q - flat Q q) := by
  rw [blend_mean,sum_sub_distrib,mul_sub,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1 ≠ 0)]

theorem mixed_short (q : Query) (h : shorter q) :
    (blend K u n).mean q = flat Q q := by
  rw [← sub_eq_zero,average_gap]
  simp only [shorter_exact _ _ _ h,sub_self,sum_const_zero,mul_zero]

theorem nonpositive {m : ℕ} (hm : 0 < m) (d : 3 ∣ m) {a b c : ℝ}
    (h : -(a+b+c) ≤ 0) : (sampler K hm).mean (.T a b c) = flat Q (.T a b c) := by
  rw [mean,← integral_table]
  apply integral_congr_ae
  filter_upwards [radial_ae] with r hr
  have v : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have w := conditional hr hm d a b c
  have f : 2 ≤ |shift m (-(a+b+c)) r| := by
    apply le_abs.mpr
    right
    unfold shift
    have u := div_nonpos_of_nonpos_of_nonneg h hr.le
    nlinarith
  rw [off f] at w
  exact sub_eq_zero.mp ((le_of_mul_le_mul_left (w.2.trans_eq (mul_zero (2*(m:ℝ))).symm)
    (by positivity : (0:ℝ) < 2*m)).antisymm w.1)

theorem mixed_triple (a b c : ℝ) :
    0 ≤ (blend K u n).mean (.T a b c) - flat Q (.T a b c) ∧
    (blend K u n).mean (.T a b c) - flat Q (.T a b c) ≤ allowance u n := by
  rw [average_gap]
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    (triple _ K (dvd_mul_right 3 _) a b c).1),?_⟩
  by_cases hs : 0 < -(a+b+c)
  · let s := -(a+b+c)
    let f := fun i => loss (resolution (u+i)) s a b c
    have p (i : ℕ) (_ : i ∈ range (n+1)) : Integrable (f i) :=
       loss_int (j := resolution u) (by unfold resolution; omega)
         (by unfold resolution; omega) (dvd_mul_right 3 _) hs rfl
    have l := integral_mono (integrable_finsetSum _ p)
      ((cover_int u n).const_mul (prefactor (resolution u))) (pointwise u n hs rfl)
    rw [integral_finsetSum _ p,integral_const_mul,cover_area] at l
    have g (i : ℕ) : (∫ t, f i t) = (sampler K (resolution_pos (u+i))).mean (.T a b c) -
        flat Q (.T a b c) := loss_mean (resolution_pos _) hs K _ _ _
    simp only [g] at l
    exact mul_le_mul_of_nonneg_left l (by positivity)
  · have g (i : ℕ) : (sampler K (resolution_pos (u+i))).mean (.T a b c) = flat Q (.T a b c) :=
      nonpositive K _ (dvd_mul_right 3 _) (le_of_not_gt hs)
    simp only [g,sub_self,sum_const_zero,mul_zero]
    exact (allowance_pos u n).le

theorem mixed_fit {D : ℕ} (h : 2*resolution (u+n) ≤ D) {z : ℝ} (p : 0 ≤ z) :
    Fit (blend K u n) D z (allowance u n) := by
  refine ⟨Filter.Eventually.of_forall ?_,?_,?_⟩
  · rintro ⟨i,w⟩
    simp only [blend,Poly.draw_dim]
    have i' := i.isLt
    unfold resolution at *
    omega
  · intro q
    by_cases e : shorter q
    · rw [mixed_short _ _ _ _ e,sub_self,abs_zero]
      exact (allowance_pos _ _).le
    cases q with
    | T a b c =>
      obtain ⟨v,l⟩ := mixed_triple K u n a b c
      rw [abs_of_nonneg v]
      exact l
    | _ => exact False.elim (e trivial)
  · intro i hi
    rw [mixed_short _ _ _ _ hi,sub_self,abs_zero]
    exact mul_nonneg p (allowance_pos _ _).le

end FlagResolution.Phase
