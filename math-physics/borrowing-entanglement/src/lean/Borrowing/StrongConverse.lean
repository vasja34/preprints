module

public import Borrowing.Rigidity

@[expose] public section

/-! Strong convergence rules out a persistent defect at any fixed copy number. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Filter Topology
variable {n q : ℕ} {t : ℝ}

theorem scaled_copy (v : Catalyst n) (hw : Antitone v) (hl : 0 < log n) (q : ℕ) [NeZero q] :
    Integrable (fun x => (amplitude v x-amplitude v (x-log q/log n))^2) ∧
    (∫ x, (amplitude v x-amplitude v (x-log q/log n))^2) = copyError v q ^ 2 := by
  let F := fun x => (logLift v x-logLift v (x-log q))^2
  have he : (fun x => (amplitude v x-amplitude v (x-log q/log n))^2) =
      fun x => log n*F (log n*x) := by
    funext x
    unfold amplitude F
    rw [← mul_sub,mul_pow,sq_sqrt hl.le,mul_sub,mul_div_cancel₀ _ hl.ne']
  rw [he,rescale_integral _ hl]
  obtain ⟨ha,hb⟩ := copy_shift q v hw
  exact ⟨(ha.comp_mul_left' hl.ne').const_mul _,hb⟩

def profileLoss (v : Catalyst n) := ∫ x, (amplitude v x-ground x)^2

theorem three_losses (a b u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (a-b)^2 ≤ 3*((a-u)^2+(b-v)^2+|u^2-v^2|) := by
  linarith only [square_root_bound hu hv,sq_nonneg ((a-u)+(b-v)),
    sq_nonneg ((a-u)-(u-v)),sq_nonneg ((b-v)+(u-v))]

theorem strong_shift_estimate (v : Catalyst n) (hw : Antitone v)
    (hl : 0 < log n) (q : ℕ) [NeZero q] (hq : log q ≤ log n) :
    copyError v q ^ 2 ≤ 6*profileLoss v + 144*(log q/log n) := by
  let t := log q/log n
  have ht : 0 ≤ t := div_nonneg (log_natCast_nonneg q) hl.le
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht,div_le_iff₀ hl,one_mul]; exact hq
  have hh := ground_shift ht'
  rw [abs_of_nonneg ht] at hh
  obtain ⟨ha,hb⟩ := scaled_copy v hw hl q
  let D := fun x => (amplitude v x-ground x)^2
  have hi : Integrable D := strong_integrable v
  have hj := hi.comp_sub_right t
  have hk : Integrable (fun x => |groundDensity x-groundDensity (x-t)|) :=
    (ground_integrable.sub (ground_integrable.comp_sub_right t)).abs
  have he : Integrable (fun x => D x+D (x-t)) := hi.add hj
  have hm : Integrable (fun x => D x+D (x-t)+|groundDensity x-groundDensity (x-t)|) := he.add hk
  rw [← hb]
  refine (integral_mono ha (hm.const_mul 3) (fun x => ?_)).trans ?_
  · dsimp only [D]
    rw [← ground_sq,← ground_sq]
    exact three_losses _ _ _ _ (ground_nonneg _) (ground_nonneg _)
  rw [integral_const_mul,integral_add he hk,integral_add hi hj,integral_sub_right_eq_self]
  change 3*(profileLoss v+profileLoss v+shiftVariation groundDensity t) ≤ 6*profileLoss v+144*t
  linarith

theorem copies_of_strong {N : ℕ → ℕ} (v : (k : ℕ) → Catalyst (N k))
    (hN : Tendsto N atTop atTop) (hv : ∀ k, Antitone (v k))
    (h : Tendsto (fun k => profileLoss (v k)) atTop (𝓝 0)) (q : ℕ) [NeZero q] :
    Tendsto (fun k => copyError (v k) q) atTop (𝓝 0) := by
  have hL : Tendsto (fun k => log (N k)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hu := (h.const_mul 6).add
    (((tendsto_const_nhds (x:=log q)).div_atTop hL).const_mul 144)
  rw [mul_zero,mul_zero,add_zero] at hu
  have ht : Tendsto (fun k => copyError (v k) q ^ 2) atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => sq_nonneg _)
    filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),
      hL.eventually (eventually_ge_atTop (log q))] with k hk hl
    exact strong_shift_estimate _ (hv k) hk _ hl
  have he (k : ℕ) : √(copyError (v k) q ^ 2) = copyError (v k) q := sqrt_sq (cost_nonneg _ _ _)
  simpa only [he,sqrt_zero] using ht.sqrt

end Borrowing
