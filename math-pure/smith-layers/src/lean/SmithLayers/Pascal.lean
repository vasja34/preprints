module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
namespace SmithLayers.Pascal

def content (n : ℕ) := (Icc 1 (n-1)).gcd n.choose

theorem value {n : ℕ} (h : 1 < n) :
    content n = if IsPrimePow n then n.minFac else 1 := by
  unfold content
  split
  · exact Choose.gcd_choose_eq_minFac_of_isPrimePow ‹_›
  · exact Choose.gcd_choose_eq_one_of_not_isPrimePow h ‹_›

/-- Vandermonde, splitting off both end terms. -/
theorem ends {n a k d : ℕ} (hk : 0 < k)
    (h : ∀ i, 0 < i → i < k → d ∣ n.choose i) :
    (n+a).choose k ≡ a.choose k + n.choose k [MOD d] := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, one_mul, mul_one]
  have a0 : d ∣ ∑ i ∈ range j, n.choose (i+1) * a.choose (j+1-(i+1)) := by
    apply dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_left
    exact h _ (by omega) (by simp only [mem_range] at hi; omega)
  have t := ((Nat.modEq_zero_iff_dvd.mpr a0).add_right (a.choose (j+1))).add_right (n.choose (j+1))
  simpa using t

theorem row_mod {n a k d : ℕ} (hk : k < n) (h : d ∣ content n) :
    (n+a).choose k ≡ a.choose k [MOD d] := by
  by_cases hz : k = 0
  · simp [hz]; rfl
  have t : ∀ i, 0 < i → i ≤ k → d ∣ n.choose i :=
    fun i hi he => dvd_trans h (gcd_dvd (mem_Icc.mpr ⟨hi,by omega⟩))
  have e := ends (a:=a) (Nat.pos_of_ne_zero hz) (fun i hi he => t i hi he.le)
  exact e.trans (by simpa using (Nat.modEq_zero_iff_dvd.mpr
    (t k (by omega) le_rfl)).add_left (a.choose k))

theorem triangular {n d m : ℕ} (a : ℕ → ℕ)
    (h : ∀ i, 0 < i → i ≤ m → (n+a i).choose i ≡ (a i).choose i [MOD d]) :
    ∀ i, 0 < i → i ≤ m → d ∣ n.choose i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hm
    have t := ends (n:=n) (a:=a i) hi (d:=d) (fun j hj e => ih j e hj (by omega))
    have u := t.symm.trans (h i hi hm)
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel
      (Nat.ModEq.refl ((a i).choose i)) (by simpa using u))

theorem main_div {n d : ℕ} (hd : d ∣ n+1)
    (h : ∀ t, 0 < t → t < n → (n+t).choose t ≡ n+1 [MOD d]) :
    d ∣ content (n+1) := by
  have u := triangular (n:=n+1) (d:=d) (m:=n-1) (fun i => i-1) (by
    intro i hi he
    rw [show n+1+(i-1)=n+i by omega, Nat.choose_eq_zero_of_lt (show i-1 < i by omega)]
    exact (h i hi (by omega)).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  apply Finset.dvd_gcd
  intro i hi
  rw [mem_Icc] at hi
  by_cases he : i = n
  · rw [he, Nat.choose_symm_of_eq_add (show n+1=n+1 by rfl), Nat.choose_one_right]
    exact hd
  exact u _ hi.1 (by omega)

/-- Difference of the d = 1 and d = n empty labels, crossed with (0,r,r).
    n = r-1. No subtraction of natural numbers is used. -/
def outer (n d : ℕ) : Prop :=
  (n+1)*((2*(n+1)) * (n+n).choose n + (2*(n+1)).choose n) ≡
    (n+1)*(2*(n+1) + (2*(n+1)).choose n * (n+1)) [MOD d]

theorem side_div {n d : ℕ} (hn : 3 ≤ n) (hd : d ∣ n)
    (h : ∀ t, 0 < t → t < n → (n+t).choose t ≡ n+1 [MOD d]) (o : outer n d) :
    d ∣ Nat.gcd (content n) 2 := by
  have one : n+1 ≡ 1 [MOD d] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  have u := triangular (n:=n) (d:=d) (m:=n-1) id (by
    intro i hi he
    simp only [id, Nat.choose_self]
    exact (h i hi (by omega)).trans one)
  have b : (n+n).choose n ≡ 2 [MOD d] := by
    simpa using ends (n:=n) (a:=n) (d:=d) (k:=n) (by omega) (fun i hi e => u i hi (by omega))
  have c := one.mul_left 2
  let z := (2*(n+1)).choose n
  have t := (one.mul ((c.mul b).add (Nat.ModEq.refl z))).symm.trans
    (Nat.ModEq.trans o (one.mul (c.add ((Nat.ModEq.refl z).mul one))))
  have v : z+2+2 ≡ z+2+0 [MOD d] := by
    convert t using 1 <;> ring
  exact Nat.dvd_gcd (Finset.dvd_gcd (fun i hi =>
    u i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2))
    (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl (z+2)) v))

theorem vertical {n d : ℕ} (hn : 3 ≤ n)
    (h : ∀ t, 0 < t → t < n → (n+t).choose t ≡ n+1 [MOD d]) (o : outer n d) :
    d ∣ content (n+1) * Nat.gcd (content n) 2 := by
  have t : n * (n+1) + 2 * (n+1) ≡ 0 + 2 * (n+1) [MOD d] := by
    have ht := (h 2 (by decide) (by omega)).mul_right 2
    rw [← Nat.add_one_mul_choose_eq (n+1) 1, Nat.choose_one_right] at ht
    convert ht using 1 <;> ring
  have f := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (2*(n+1))) t)
  have cop : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (by simp)
  have eq := Nat.gcd_eq_left f
  rw [cop.gcd_mul] at eq
  have X := side_div hn (Nat.gcd_dvd_right d n) (fun i hi e =>
    (h i hi e).of_dvd (Nat.gcd_dvd_left d n)) (Nat.ModEq.of_dvd (Nat.gcd_dvd_left d n) o)
  have Y := main_div (Nat.gcd_dvd_right d (n+1)) (fun i hi e =>
    (h i hi e).of_dvd (Nat.gcd_dvd_left d (n+1)))
  exact eq ▸ (mul_comm (Nat.gcd d n) (Nat.gcd d (n+1)) ▸ mul_dvd_mul Y X :
    Nat.gcd d n * Nat.gcd d (n+1) ∣ _)

/-- The nonempty tags obey y = z modulo every divisor of content (r-1).
    Use k=d-j>0 and h=r-d>0, so h+k ≤ r-1. -/
theorem nonempty_mod {n h k m : ℕ} (hm : m ∣ content n)
    (hk : 0 < k) (hx : h+k ≤ n) (ht : k < n) :
    (n+1+h+k).choose k ≡ (h+k).choose k +
      (n+h).choose h * (n+h+k).choose (k-1) [MOD m] := by
  have t := row_mod (a:=h+k+1) ht hm
  have u := row_mod (a:=h) (k:=h) (by omega) hm
  have v := row_mod (a:=h+k) (k:=k-1) (by omega) hm
  rw [Nat.choose_self] at u
  rw [show n+1+h+k=n+(h+k+1) by omega]
  have e : (h+k+1).choose k = (h+k).choose k + (h+k).choose (k-1) := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.choose_succ_succ', Nat.add_comm _ ((h+k.succ).choose _), Nat.succ_sub_one]
  rw [e] at t
  rw [← Nat.add_assoc n] at v
  have w := (u.mul v).symm
  rw [one_mul] at w
  exact t.trans (Nat.ModEq.add (Nat.ModEq.refl _) w)

theorem empty_mod {n h b : ℕ} (hm : 2 ∣ content n) (hx : h < n) :
    b * (n+h).choose h ≡ b [MOD 2] := by
  simpa using (row_mod (a:=h) hx hm).mul_left b

/-- The y-projection in the x=0 plane has the same content as the x-projection.
    The rows with d=n and k=1..n-1 suffice for the upper bound. -/
theorem second_projection {n m : ℕ} (hn : 3 ≤ n)
    (hyp : ∀ k, 0 < k → k < n → (n+1+(1+k)).choose k ≡ (1+k).choose k [MOD m]) :
    m ∣ content (n+1) := by
  have t := triangular (d:=m) (n:=n+1) (m:=n-1) (fun i => 1+i)
    (fun i hi he => hyp i hi (by omega))
  apply Finset.dvd_gcd
  intro i hi
  rw [mem_Icc] at hi
  by_cases he : i = n
  ·
    rw [he, Nat.choose_symm_of_eq_add (show n+1=n+1 by rfl)]
    exact t 1 (by omega) (by omega)
  exact t i hi.1 (by omega)

end SmithLayers.Pascal
