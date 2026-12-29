module

public import FlagResolution.Tracking
public import FlagResolution.ShellLower
public import FlagResolution.Rates

/-! # One query attaining the leading coefficient for the constructed law -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Set Filter Topology Real

def hard (m : ℕ) := Query.T (singleCut m (√3)) (doubleCut m (√3)) (doubleCut m (√3))

variable {m : ℕ} {u : ℝ} (K : Type) [Field K]

theorem hard_error (h : 6 ≤ m) (d : 3 ∣ m) (p : 0 ≤ u)
    (b : ∀ r ∈ Icc (lo m (√3)) (hi m (√3)), u ≤ logWeight r) (hm : 0 < m) :
    4*u/3 - 9/(m:ℝ) ≤ (2*(m:ℝ))^2 *
      ((sampler K hm).mean (hard m) - flat Q (hard m)) := by
  have f : Integrable (fun r => response m r (hard m)) radial := (joint hm (hard m)).integral_prod_left
  have i : Integrable (fun r => error m r (singleCut m (√3)) (doubleCut m (√3)) (doubleCut m (√3)))
      radial := f.sub (clipped_int _)
  have v : (2:ℝ) < m := by exact_mod_cast (by omega : 2 < m)
  have l := reverse_average v (show 0 < √(3:ℝ) by positivity) p b
  have y := integral_mono_ae ((tent_int m (√3)).sub (integrable_const (9/(2*(m:ℝ)^2))))
      (i.const_mul (2*(m:ℝ))) (radial_ae.mono fun r hr => tracks h d (√3) hr)
  simp only [Pi.sub_apply] at y
  rw [integral_sub (tent_int m (√3)) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at y
  rw [mean,← integral_table,← integral_sub f (clipped_int _)]
  have k := (sub_le_sub l (le_refl _)).trans y
  have t := mul_le_mul_of_nonneg_left k (show 0 ≤ 2*(m:ℝ) by positivity)
  apply le_trans _ (t.trans_eq (by rw [← mul_assoc,← sq]; rfl))
  exact le_of_eq (by field_simp;ring)

def attainedError (K : Type) [Field K] (D : ℕ) := if h : 6 ≤ D then
  (sampler K (bins_pos h)).mean (hard (bins D)) - flat Q (hard (bins D)) else 0

theorem attained_upper (D : ℕ) (h : 6 ≤ D) : attainedError K D ≤ upper D := by
  rw [attainedError,dite_eq_left h]
  exact (triple (bins_pos h) K (dvd_mul_right 3 _) _ _ _).2

theorem grows : Tendsto bins atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (2*m+6)] with D hd
  have := room D
  omega

theorem attained_limit :
    Tendsto (fun D : ℕ => (D:ℝ)^2 * attainedError K D) atTop (𝓝 (4*peak/3)) := by
  refine tendsto_order.2 ⟨fun t ht => ?_,fun t ht => ?_⟩
  · obtain ⟨c,hc,cp⟩ := exists_between (show max 0 (3*t/4) < peak by
      exact max_lt peak_pos (by linarith))
    have c0 : 0 ≤ c := by linarith [le_max_left 0 (3*t/4)]
    have t0 : t < 4*c/3-0 := by linarith [le_max_right 0 (3*t/4)]
    have v := (tendsto_natCast_atTop_atTop (R := ℝ)).comp grows
    have q := ((v.const_div_atTop 9).const_sub (4*c/3)).eventually (lt_mem_nhds t0)
    filter_upwards [q,grows.eventually (high_weight cp),grows.eventually (eventually_ge_atTop 6),
      eventually_ge_atTop 6] with D qd a b hd
    apply lt_of_lt_of_le qd
    apply le_trans (hard_error K b (dvd_mul_right 3 _) c0 a (bins_pos hd))
    have n := (triple (bins_pos hd) K (dvd_mul_right 3 _) (singleCut (bins D) (√3))
      (doubleCut (bins D) (√3)) (doubleCut (bins D) (√3))).1
    rw [attainedError,dite_eq_left hd]
    apply mul_le_mul_of_nonneg_right _ n
    gcongr
    exact_mod_cast (room D).1
  · filter_upwards [upper_limit.eventually (gt_mem_nhds ht),eventually_ge_atTop 6] with D hd hp
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (attained_upper K D hp)
      (sq_nonneg (D:ℝ))) hd

end FlagResolution.Phase
