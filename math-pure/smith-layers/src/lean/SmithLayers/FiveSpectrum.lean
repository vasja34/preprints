module

public import SmithLayers.Ambient
public import SmithLayers.Global
public import SmithLayers.Counterexample

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

set_option synthInstance.maxSize 256

def two : Nat.Primes := ⟨2,by decide⟩
def five : Nat.Primes := ⟨5,by decide⟩

def charge (p : Nat.Primes) := if p.val = 5 then 3 else if p.val = 2 then 1 else 0
def visible (p : Nat.Primes) := p.val = 2 ∨ p.val = 5

instance visible_dec (p : Nat.Primes) : Decidable (visible p) := by
  unfold visible
  infer_instance

theorem prime_val (p : Nat.Primes) {q : ℕ} (hq : q.Prime) :
    padicValInt p.val (q : ℤ) = if p.val = q then 1 else 0 := by
  rw [value_eq,Int.natAbs_natCast,hq.factorization,Finsupp.single_apply]

theorem ten_val (p : Nat.Primes) :
    padicValInt p.val 10 = if visible p then 1 else 0 := by
  have : Fact p.val.Prime := ⟨p.2⟩
  rw [show (10 : ℤ) = (↑(2 : ℕ) : ℤ) * ↑(5 : ℕ) by decide,
    padicValInt.mul (by decide) (by decide),prime_val p Nat.prime_two,prime_val p (by decide)]
  unfold visible
  split_ifs <;> omega

theorem ten_pow (p : Nat.Primes) (k : ℕ) :
    padicValInt p.val (10^k) = if visible p then k else 0 := by
  have : Fact p.val.Prime := ⟨p.2⟩
  induction k with
  | zero => simp [padicValInt.one]
  | succ k ih =>
    rw [pow_succ,padicValInt.mul (by positivity) (by decide),ih,ten_val]
    split <;> simp

theorem ten_visible (p : Nat.Primes) (v : visible p) {k : ℕ} (a : 0 < k) :
    (p.val : ℤ) ∣ 10^k := by
  have : Fact p.val.Prime := ⟨p.2⟩
  have e := padicValInt_dvd_iff (p := p.val) 1 (10^k)
  rw [pow_one,ten_pow, ite_eq_left v] at e
  exact e.mpr (by omega)

theorem panels (n : ℕ) (p : Nat.Primes) (N : ℕ) :
    spectrum p (entries n) N = Fintype.card (FreeTags n) * N + spectrum p (baseEntries n) N := by
  unfold Measure.spectrum entries
  simp only [Fintype.sum_sum_type,padded,Sum.elim_inl, Sum.elim_inr, one_ne_zero,
    ↓reduceIte, padicValInt.one,_root_.min_zero, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rfl

theorem base_five : baseEntries 4 = ![5,5,10] := by decide

theorem at_five (p : Nat.Primes) (N : ℕ) :
    spectrum p (entries 4) N = 42*N + charge p * min N 1 := by
  have f : padicValInt p.val 5 = if p.val = 5 then 1 else 0 :=
    prime_val p (q:=5) (by decide)
  rw [panels,free_size,base_five,show Nat.choose (2*(4+1)) (4+1) - Nat.choose (2*(4+1)) 4 = 42 by decide]
  simp [Measure.spectrum,Fin.sum_univ_three, f, ten_val,charge,visible]
  split_ifs <;> omega



theorem cut_five :
    Fintype.card (Labels 4) = 639 ∧ Fintype.card (Rows 4) = 770 ∧
    Fintype.card (Pivots 4) = 594 ∧ Fintype.card (FreeTags 4) = 42 ∧
    (intMatrixCast ℚ (cut 4 plain)).rank = 597 ∧
    (columns (cut 4 plain)).relIndex (saturation (columns (cut 4 plain))) = 250 := by
  rw [show Fintype.card (Labels 4) = _ from (shape 4 Empty).2,(shape 4 Empty).1,
    cut_rank (by decide),pivot_count,free_size,cut_index (by decide),Fintype.card_empty]
  decide

theorem sum_five :
    (intMatrixCast ℚ (total 4)).rank = 1875 ∧
    (columns (total 4)).relIndex (saturation (columns (total 4))) = 250 := by
  obtain ⟨a,_,_,_,b,c⟩ := cut_five
  rw [ambient_rank (by decide),a,b, (ambient_smith (n:=4) (by decide)).1.index,pad_volume,
    ← (cut_smith (n:=4) (by decide)).1.index,c]
  decide

theorem charge_valuation (p : Nat.Primes) : (250 : ℕ).factorization p.val = charge p := by
  have h : (250 : ℕ) = 2 * 5^3 := by decide
  rw [h,Nat.factorization_mul (by decide) (by decide),Nat.factorization_pow,
    Nat.prime_two.factorization, (show Nat.Prime 5 by decide).factorization]
  simp [charge,Finsupp.single_apply]
  split_ifs <;> omega

theorem log_formula (k : ℕ) (a : 0 < k) :
    HasSum (fun p : Nat.Primes => Real.log p.val *
      (Measure.spectrum p (entries 4) (padicValInt p.val (10^k)) : ℝ))
      (42 * k * Real.log 10 + Real.log 250) := by
  have u := (has_sum_log_mul_padic_val_int (10^k)).mul_left (42 : ℝ)
  have t := has_sum_log_mul_padic_val_int 250
  rw [Int.cast_pow,Int.cast_ofNat,abs_of_pos (by positivity),Real.log_pow,← mul_assoc] at u
  rw [Int.cast_ofNat,abs_of_pos (by positivity)] at t
  refine (u.add t).congr_fun ?_
  intro p
  have v : padicValInt p.val 250 = charge p := by rw [value_eq]; exact charge_valuation p
  have r : charge p * min (padicValInt p.val (10^k)) 1 = charge p := by
    rw [ten_pow]
    unfold charge visible
    split_ifs <;> omega
  rw [at_five,r,v]
  push_cast
  ring

end SmithLayers.Tensor
