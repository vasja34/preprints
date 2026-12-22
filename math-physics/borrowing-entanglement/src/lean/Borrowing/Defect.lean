module

public import Borrowing.Alignment

@[expose] public section

/-! Absorb the test weight before taking a limit. This prevents mass escaping at either pole. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {m n : ℕ} {b : ℝ}

def remainderRate (m : ℕ) (b P Y : ℝ) := |P| * alignmentBound m P Y / b

theorem defect_estimate {F A P Y D K : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (hF : F = Y^2+P^2*(A-1)-P*D) (hF' : 0 ≤ F)
    (hA : P^2*A ≤ P^2 + 2*F + 2*Y^2) (hd : b*|D-P*A| ≤ K*A)
    (he : |P| * K/b ≤ P^2/4) :
    P^2*F ≤ 2*P^2*(Y^2-P^2)+2*(|P| * K/b)*(P^2+2*Y^2) := by
  have hr : F ≤ Y^2-P^2+|P| * K/b*A := by
    rw [hF,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hb]
    have hm := mul_le_mul_of_nonneg_left hd (abs_nonneg P)
    have ha := mul_le_mul_of_nonneg_left (neg_le_abs (P*(D-P*A))) hb.le
    rw [abs_mul] at ha
    linarith only [hm,ha]
  have hx := mul_le_mul_of_nonneg_left hA (show 0 ≤ |P| * K/b by positivity)
  linarith only [hx,mul_le_mul_of_nonneg_left hr (sq_nonneg P),
    mul_le_mul_of_nonneg_right he hF']

def alignmentError (b : ℝ) (w : Catalyst n) (r p : Spectrum m) :=
  lengthOf (displacement b (signedRate r p) (branch w r) (branch w p))

theorem alignment_error (hb : 4 ≤ b) (hm : 80*(m:ℝ) ≤ b) (hn : 0 < n) (hl : b^2 = log n)
    (w : Catalyst n) (r p : Spectrum m)
    (he : remainderRate m b (signedRate r p) (b^2*cost w r p) ≤ signedRate r p ^ 2/4) :
    signedRate r p ^ 2 * alignmentError b w r p ^ 2 ≤
      2*signedRate r p ^ 2*((b^2*cost w r p)^2-signedRate r p ^ 2) +
      2*remainderRate m b (signedRate r p) (b^2*cost w r p)*
        (signedRate r p ^ 2+2*(b^2*cost w r p)^2) := by
  have ha := displacement_norm (signedRate r p) hb (v:=branch w p) (branch_unit w r)
  have ht := displacement_weight (signedRate r p) hb (v:=branch w p) (branch_unit w r)
  have hd : lengthOf (fun i => branch w p i-branch w r i) = cost w r p := cost_symm w p r
  rw [hd] at ha ht
  have := cost_nonneg w r p
  exact defect_estimate (by linarith : 0 < b) (by unfold alignmentBound; positivity)
    ha (sq_nonneg _) ht (align hb hm hn hl w r p) he

def margin (n : ℕ) := √(log n)

theorem margin_sq (n : ℕ) : margin n ^ 2 = log n := sq_sqrt (log_natCast_nonneg n)

theorem margin_limit : Tendsto (fun n : ℕ => margin (n+1)) atTop atTop :=
  tendsto_sqrt_atTop.comp log_rank_limit

abbrev Sequence := (n : ℕ) → Catalyst (n+1)

def scaledError (w : Sequence) (r p : Spectrum m) (n : ℕ) :=
  log (n+1 : ℕ) * cost (w n) r p

def optimalAt (w : Sequence) (r p : Spectrum m) :=
  Tendsto (scaledError w r p) atTop (𝓝 (π * gap r p))

theorem remainder_limit {w : Sequence} {r p : Spectrum m} (h : optimalAt w r p) :
    Tendsto (fun n => remainderRate m (margin (n+1)) (signedRate r p) (scaledError w r p n))
      atTop (𝓝 0) := by
  unfold optimalAt at h
  unfold remainderRate alignmentBound
  exact (tendsto_const_nhds.mul
    (((tendsto_const_nhds.mul (h.pow 2)).add (tendsto_const_nhds.mul h)).add
      tendsto_const_nhds)).div_atTop margin_limit


theorem aligned {w : Sequence} {r p : Spectrum m} (hg : 0 < gap r p) (h : optimalAt w r p) :
    Tendsto (fun n => alignmentError (margin (n+1)) (w n) r p) atTop (𝓝 0) := by
  let P := signedRate r p
  let V := fun n => remainderRate m (margin (n+1)) P (scaledError w r p n)
  let F := fun n => alignmentError (margin (n+1)) (w n) r p
  have hp : 0 < P^2 := by rw [← sq_abs,abs_signed]; positivity
  have hh : Tendsto V atTop (𝓝 0) := remainder_limit h
  have hs : Tendsto (fun n => scaledError w r p n ^ 2) atTop (𝓝 (P^2)) := by
    rw [← sq_abs,abs_signed]; exact Tendsto.pow h 2
  have hu : Tendsto (fun n => 2*P^2*(scaledError w r p n ^ 2-P^2) +
      2*V n*(P^2+2*scaledError w r p n ^ 2)) atTop (𝓝 0) := by
    convert (show Tendsto _ atTop (𝓝 (2*P^2*(P^2-P^2)+2*0*(P^2+2*P^2))) from
      (tendsto_const_nhds (x:=2*P^2) |>.mul (hs.sub_const (P^2))).add
        ((hh.const_mul 2).mul ((hs.const_mul 2).const_add (P^2)))) using 2
    ring
  have hv : Tendsto (fun n => P^2*F n ^ 2) atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun n => by positivity)
    filter_upwards [margin_limit.eventually (eventually_ge_atTop 4),
      margin_limit.eventually (eventually_ge_atTop (80*m:ℝ)),
      hh.eventually (gt_mem_nhds (show (0:ℝ) < P^2/4 by positivity))] with n hb hm he
    have hc := alignment_error hb hm (Nat.succ_pos n) (margin_sq _) (w n) r p
    rw [margin_sq] at hc
    exact hc (le_of_lt he)
  have ht := (hv.div_const (P^2)).sqrt
  have hf (n : ℕ) : √(F n ^ 2) = F n := sqrt_sq (length_nonneg _)
  simpa only [mul_div_cancel_left₀ _ hp.ne',hf,zero_div,sqrt_zero] using ht

end Borrowing
