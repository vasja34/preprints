module
public import Calibration.Ripple
public import Calibration.Scale
@[expose] public section
noncomputable section
namespace Calibration
open Real

theorem approx (a : ℝ) {M : ℕ} (hM : 0 < M) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ ∃ p : ℤ, IsCoprime p (q:ℤ) ∧ |q*a-p| ≤ 1/(M+1:ℝ) := by
  obtain ⟨r,h,hr⟩ := exists_rat_abs_sub_le_and_den_le a hM
  refine ⟨r.den,r.pos,hr,r.num,Int.isCoprime_iff_gcd_eq_one.mpr ?_,?_⟩
  · simpa [Int.gcd] using (show r.num.natAbs.gcd r.den = 1 from r.reduced)
  · rw [Rat.cast_def] at h
    have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
    have hm := mul_le_mul_of_nonneg_right h hd.le
    rw [← abs_of_pos hd, ← abs_mul,abs_of_pos hd,sub_mul,div_mul_cancel₀ _ hd.ne',mul_comm a] at hm
    exact hm.trans (by field_simp; exact le_rfl)

theorem suffices_bad {a : ℝ} (ha : 1 < a) (h : bad a) : uniform a := by
  obtain ⟨c,hc,hb⟩ := h
  let K := ⌈a⌉₊
  have hk : a ≤ (K:ℝ) := Nat.le_ceil _
  let L := (K:ℝ)+1
  have hl : 1 ≤ L := by unfold L; simp
  have hl0 : 0 < L := by linarith
  refine ⟨L + 6/c*L,by positivity,fun N hn e he ht => ?_⟩
  obtain ⟨i,hN,hs,hd,_⟩ := cutoff (K := K) (d := 2) (fun i => i+1) rfl
    (fun i => by omega) (fun i => by omega) hn (Real.sqrt_nonneg e)
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  let M := i+1
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨q,hq,hqm,p,hp,hd'⟩ := approx a hM
  have hQ : (0:ℝ) < q := by positivity
  have hM' : (0:ℝ) < M := by positivity
  have hqm' : (q:ℝ) ≤ M := by exact_mod_cast hqm
  have hδ : (q:ℝ) * |q*a-p| ≤ q/(M+1:ℝ) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hd' hQ.le
  have ht' : q/(M+1:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hcost := (Nat.add_le_add_left (Nat.mul_le_mul_left (K+1) (Nat.sub_le_sub_right hqm 1)) 1).trans hN
  apply weaken (schedule_bound ha hk he hq hp le_rfl (hδ.trans ht') hcost)
  have he' := cost_noise he ((mul_le_mul_of_nonneg_right hqm' (sqrt_nonneg e)).trans hs)
  have hsmall := (le_div_iff₀ (by positivity)).mp ((hb q hq p).trans hδ)
  have hdiv : 1/(q:ℝ) ≤ 1/c * (1/(M:ℝ)) := by
    field_simp
    linarith
  change 1/(M:ℝ) ≤ ((2:ℕ):ℝ)*(L/(N+K:ℝ) + √e) at hd
  have hr : L/(N+K:ℝ) ≤ L/(N:ℝ) := div_le_div_of_nonneg_left hl0.le (by positivity) (by simp)
  have hscale : 1/(q:ℝ) ≤ 1/c * (2*L*(1/N + √e)) := by
    apply hdiv.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hd.trans
    push_cast
    rw [div_eq_mul_inv L (N:ℝ)] at hr
    rw [one_div]
    linarith [mul_le_mul_of_nonneg_right hl (sqrt_nonneg e)]
  change L*q*e + (1+2*1)/q ≤ (L + 6/c*L)*(1/(N:ℝ) + √e)
  have hf : 0 ≤ L * (1/(N:ℝ)) := by positivity
  simp only [div_eq_mul_inv] at hscale hf ⊢
  linarith [mul_le_mul_of_nonneg_left he' hl0.le]

theorem classification {a : ℝ} (ha : 1 < a) : uniform a ↔ bad a :=
  ⟨forces_bad,suffices_bad ha⟩

def value (a : ℝ) (N : ℕ) (e : ℝ) := sInf {b : ℝ | cert a N e b}

theorem minimax {N : ℕ} {e : ℝ} (hn : 0 < N) (he : 0 ≤ e) (ht : e ≤ 1/2) :
    max (1/(N:ℝ)) (√e/(4*π)) ≤ value (√2) N e ∧
      value (√2) N e ≤ 18/(N+2:ℝ) + 9*√e := by
  have h := sharp_upper hn he ht
  exact ⟨le_csInf ⟨_,h⟩ (fun _ hb => max_le (budget_lower ratio.1 he hb)
    (precision_lower ratio.1 he ht hb)),csInf_le ⟨_,fun _ hb => budget_lower ratio.1 he hb⟩ h⟩

end Calibration
