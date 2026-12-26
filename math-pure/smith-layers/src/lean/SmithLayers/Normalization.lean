module

public import SmithLayers.Counts

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

open Filter Topology Pascal
open scoped Classical
set_option synthInstance.maxSize 256

variable {n : ℕ} (p : Nat.Primes)

def indexAt (n : ℕ) :=
  (columns (total n)).relIndex (saturation (columns (total n)))

def chargeAt (n : ℕ) (p : Nat.Primes) := (indexAt n).factorization p.val
def average (n : ℕ) (p : Nat.Primes) : ℝ :=
  (chargeAt n p : ℝ) / Fintype.card (HeavyWord n)

theorem copy_size (n : ℕ) :
    Fintype.card (HeavyWord n) = 2^(2*(n+1)+1) := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_option,Fintype.card_coe,card_range]

theorem index_formula (b : 3 ≤ n) : indexAt n = content (n+1)^3 * eps n := by
  have a : 1 ≤ n := by omega
  rw [indexAt,(ambient_smith a).1.index,pad_volume,← (cut_smith a).1.index,cut_index a,
    ite_eq_right (show n ≠ 1 by omega),ite_eq_right (show n ≠ 2 by omega)]

theorem primary_val (b : 1 < n) :
    (content n).factorization p.val = if ∃ k, 0 < k ∧ p.val ^ k = n then 1 else 0 := by
  split
  · obtain ⟨k,t,rfl⟩ := ‹∃ k, 0 < k ∧ p.val ^ k = n›
    rw [content_prime p.property t,p.property.factorization_self]
  exact Nat.factorization_eq_zero_of_not_dvd (mt (prime_test b p.property).mp ‹_›)

theorem extra_val (b : 1 < n) :
    (eps n).factorization p.val =
      if p.val = 2 ∧ ∃ k, 0 < k ∧ 2 ^ k = n then 1 else 0 := by
  rw [parity_test b]
  split
  · rename_i e
    simp [Nat.prime_two.factorization,Finsupp.single_apply,e]
  · simp [‹¬ ∃ k, 0 < k ∧ 2 ^ k = n›]

theorem charges (b : 3 ≤ n) :
    chargeAt n p =
      3 * (if ∃ k, 0 < k ∧ p.val ^ k = n+1 then 1 else 0) +
      (if p.val = 2 ∧ ∃ k, 0 < k ∧ 2 ^ k = n then 1 else 0) := by
  rw [chargeAt,index_formula b,Nat.factorization_mul (pow_ne_zero _
    (content_pos (by omega)).ne') (eps_pos (by omega)).ne',Nat.factorization_pow,
    _root_.add_apply,_root_.smul_apply,smul_eq_mul,primary_val p (by omega),extra_val p (by omega)]

theorem five_average : average 4 five = 3/2048 ∧ average 4 two = 1/2048 := by
  have e : indexAt 4 = 250 := by rw [index_formula (by decide)]; decide
  simp only [average,chargeAt,copy_size,e,charge_valuation]
  norm_num [charge,five,two]

theorem weighted_average (b : 3 ≤ n) :
    HasSum (fun q : Nat.Primes => Real.log q.val * average n q)
      ((3 * Real.log (content (n+1)) + Real.log (eps n)) / Fintype.card (HeavyWord n)) := by
  have a := has_sum_log_mul_padic_val_int (indexAt n : ℤ)
  have e : Real.log (indexAt n) = 3 * Real.log (content (n+1)) + Real.log (eps n) := by
    rw [index_formula b,Nat.cast_mul,Nat.cast_pow,
      Real.log_mul (by exact_mod_cast pow_ne_zero 3 (content_pos (by omega)).ne')
        (by exact_mod_cast (eps_pos (by omega)).ne'),Real.log_pow]
    norm_num
  rw [Int.cast_natCast,Nat.abs_cast,e] at a
  refine (a.div_const _).congr_fun ?_
  intro q
  rw [value_eq,Int.natAbs_natCast,average,chargeAt,mul_div_assoc]

theorem log_bound (b : 3 ≤ n) :
    (3 * Real.log (content (n+1)) + Real.log (eps n)) / Fintype.card (HeavyWord n) ≤
      (3 * Real.log (n+1) + Real.log 2) / 2^(2*(n+1)+1) := by
  rw [copy_size,Nat.cast_pow,Nat.cast_ofNat]
  have c : content (n+1) ≤ n+1 := by
    rw [Pascal.value (by omega)]
    split
    · exact Nat.minFac_le (by omega)
    omega
  have d := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right (content n) 2)
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast content_pos (by omega))
      (by exact_mod_cast c)) (by norm_num))
    (Real.log_le_log (by exact_mod_cast eps_pos (by omega))
      (by unfold eps; exact_mod_cast d))) (by positivity)

theorem everywhere (N : ℕ) : ∃ n > N, 3 ≤ n ∧ 3 ≤ chargeAt n p := by
  have e : N+4 < p.val ^ (N+4) :=
    (Nat.lt_two_pow_self (n:=N+4)).trans_le (Nat.pow_le_pow_left p.property.two_le _)
  let m := p.val ^ (N+4) - 1
  have b : 3 ≤ m := by unfold m; omega
  refine ⟨m,by unfold m; omega,b,?_⟩
  have t : ∃ k, 0 < k ∧ p.val ^ k = m+1 := ⟨N+4,by omega,by unfold m; omega⟩
  rw [charges p b,ite_eq_left t,mul_one]
  exact Nat.le_add_right _ _

theorem uniform_loss : Tendsto (fun m => ⨆ q, average m q) atTop (𝓝 0) := by
  have r : Tendsto (fun m : ℕ => (4:ℝ)/2^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r ?_ ?_
  · apply Eventually.of_forall
    intro m
    change 0 ≤ ⨆ q, average m q
    exact Real.iSup_nonneg fun q => by unfold average; positivity
  filter_upwards [eventually_ge_atTop 3] with m hm
  apply ciSup_le
  intro q
  have l : chargeAt m q ≤ 4 := by rw [charges q hm]; split_ifs <;> decide
  rw [average,copy_size,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div₀ (by norm_num) (by exact_mod_cast l) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem log_loss : Tendsto (fun n : ℕ =>
    (3 * Real.log (content (n+1)) + Real.log (eps n)) / Fintype.card (HeavyWord n))
    atTop (𝓝 0) := by
  have r : Tendsto (fun m : ℕ => (3*(m:ℝ)+1)/2^m) atTop (𝓝 0) := by
    have x := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).const_mul 3
    have y := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
    simpa only [pow_zero,pow_one,mul_zero,add_zero,add_div,mul_div_assoc] using x.add y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have u := Real.log_nonneg (show 1 ≤ (content (m+1) : ℝ) by
      exact_mod_cast (content_pos (by omega) : 0 < content (m+1)))
    have v := Real.log_nonneg (show 1 ≤ (eps m : ℝ) by
      exact_mod_cast (eps_pos (by omega) : 0 < eps m))
    exact div_nonneg (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 3] with m hm
  refine (log_bound hm).trans (div_le_div₀ (by positivity) ?_ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))
  have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < m+1 by positivity)
  have c := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith


end SmithLayers.Tensor
