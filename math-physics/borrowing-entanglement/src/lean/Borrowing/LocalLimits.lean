module

public import Borrowing.LocalLaw

@[expose] public section

/-! Sharp local constants at the binary symmetry point. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {ι : Type*} {l : Filter ι} {n : ℕ}

theorem optimized_local (N : ι → ℕ) (d : ι → ℝ) (hn : ∀ i, 0 < N i)
    (hd : Tendsto d l (𝓝[>] 0)) (ht : Tendsto (fun i => (N i:ℝ)*d i) l (𝓝 0)) :
    Tendsto (fun i => √(N i)*best (N i) fair (nearby (d i))/d i) l (𝓝 1) := by
  have h0 := tendsto_nhdsWithin_iff.mp hd |>.1
  have hu : Tendsto (fun i => (1-4*N i*d i)^2) l (𝓝 1) := by
    simpa only [mul_assoc,mul_zero,sub_zero,one_pow] using ((ht.const_mul 4).const_sub 1).pow 2
  have hv : Tendsto (fun i => (1+8*N i*d i^2)/(1-2*N i*d i)) l (𝓝 1) := by
    simpa only [sq,mul_assoc,mul_zero,sub_zero,add_zero,div_one] using!
      (((ht.mul h0).const_mul 8).const_add 1).div ((ht.const_mul 2).const_sub 1) (by norm_num)
  have he : ∀ᶠ i in l, 0 < d i ∧ d i ≤ 1/2 ∧ 4*N i*d i ≤ 1 := by
    filter_upwards [hd.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)),
      ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with i hi hi'
    exact ⟨hi.1,hi.2.le,by linarith⟩
  have hh : Tendsto (fun i => N i*best (N i) fair (nearby (d i))^2/binaryCharge (d i))
      l (𝓝 1) := by
    have hs := he.mono fun i h => by
      let _ : NeZero (N i) := ⟨(hn i).ne'⟩
      exact binary_squeeze h.1 h.2.1 h.2.2
    exact hu.squeeze' hv (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
  have hh' := (hh.mul (charge_limit.comp hd)).sqrt
  rw [one_mul,sqrt_one] at hh'
  apply hh'.congr'
  filter_upwards [he] with i hi
  let _ : NeZero (N i) := ⟨(hn i).ne'⟩
  have hp := hi.1
  have hb := ((sq_pos_of_pos hp).trans_le (charge_lower hp.le hi.2.1)).ne'
  have hs := best_nonneg (n:=N i) fair (nearby (d i))
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hb,← sq_sqrt (Nat.cast_nonneg (α:=ℝ) (N i)),
    ← mul_pow,← div_pow,sqrt_sq (by positivity),sqrt_sq (sqrt_nonneg _)]

theorem binary_derivative (n : ℕ) [NeZero n] :
    Tendsto (fun d => best n fair (nearby d)/d) (𝓝[>] 0) (𝓝 (1/√n)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : Tendsto (fun d : ℝ => (n:ℝ)*d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).const_mul (n:ℝ))
  have hh := optimized_local (fun _ => n) id (fun _ => hn) tendsto_id ht
  apply (hh.div_const (√n)).congr'
  exact Eventually.of_forall fun d => by
    simp only [id_eq]
    rw [div_right_comm,mul_div_cancel_left₀ _ (by positivity)]


theorem frozen_derivative (w : Catalyst n) :
    Tendsto (fun d => cost w fair (nearby d)/d) (𝓝[>] 0) (𝓝 1) := by
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ l j,
      (twin w l d - productEntry w fair l)^2 ≤ (twin w l d - productEntry w fair j)^2 :=
    eventually_all.mpr fun l => eventually_all.mpr fun j => fixed_block w l j
  have he := charge_limit.sqrt
  rw [sqrt_one] at he
  apply he.congr'
  filter_upwards [h,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with d ht hd
  have hp := hd.1
  have hc := cost_nonneg w fair (splitPair d hp.le hd.2.le)
  rw [nearby_value hp.le hd.2.le,← fixed_charge w hp.le hd.2.le ht,← div_pow,
    sqrt_sq (div_nonneg hc hp.le)]

theorem local_ratio (w : Catalyst n) [NeZero n] :
    Tendsto (fun d => cost w fair (nearby d)/best n fair (nearby d)) (𝓝[>] 0) (𝓝 (√n)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have he := (frozen_derivative w).div (binary_derivative n) (by positivity)
  rw [one_div,one_div,inv_inv] at he
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with d hd
  exact div_div_div_cancel_right₀ hd.1.ne' _ _

end Borrowing
