module
public import Calibration.Mesh
@[expose] public section
noncomputable section
namespace Calibration

theorem cutoff {K N d : ℕ} {s : ℝ} (Q : ℕ → ℕ) (h0 : Q 0 = 1)
    (hg : ∀ i, Q i < Q (i+1)) (hm : ∀ i, Q (i+1) ≤ d*Q i)
    (hn : 0 < N) (hs : 0 ≤ s) (ht : s ≤ 1) :
    ∃ i, 1+(K+1)*(Q i-1) ≤ N ∧ Q i*s ≤ 1 ∧
      (1/(Q i:ℝ) ≤ d*(((K:ℝ)+1)/(N+K) + s)) ∧
      ¬(1+(K+1)*(Q (i+1)-1) ≤ N ∧ Q (i+1)*s ≤ 1) := by
  classical
  have hp (i : ℕ) : i+1 ≤ Q i := by
    induction i with
    | zero => omega
    | succ i ih => have := hg i; omega
  let ok := fun i => 1+(K+1)*(Q i-1) ≤ N ∧ Q i*s ≤ 1
  have start : ok 0 := by simpa [ok,h0] using And.intro (Nat.one_le_iff_ne_zero.mpr hn.ne') ht
  have ex : ∃ i, ¬ok i := by
    refine ⟨N,fun h => ?_⟩
    have := h.1
    rw [Nat.add_mul,one_mul] at this
    have := hp N
    omega
  have hi : 0 < Nat.find ex := Nat.pos_of_ne_zero fun h => Nat.find_spec ex (h.symm ▸ start)
  let i := Nat.find ex - 1
  have yes : ok i := not_not.mp (Nat.find_min ex (show i < Nat.find ex by omega))
  have no : ¬ok (i+1) := by rw [show i+1 = Nat.find ex by omega]; exact Nat.find_spec ex
  refine ⟨i,yes.1,yes.2,?_,no⟩
  have hQ : (0:ℝ) < Q i := by exact_mod_cast (by have := hp i; omega : 0 < Q i)
  have hD : (Q (i+1):ℝ) ≤ d*(Q i:ℝ) := by exact_mod_cast hm i
  have hN : (0:ℝ) < N + (K:ℝ) := by positivity
  rw [div_le_iff₀ hQ]
  by_cases h : 1+(K+1)*(Q (i+1)-1) ≤ N
  · have hh := lt_of_not_ge (fun h' => no ⟨h,h'⟩)
    have hz : 0 ≤ (d:ℝ)*(((K:ℝ)+1)/(N+K)) * Q i := by positivity
    linarith [mul_le_mul_of_nonneg_right hD hs]
  · have hz : N + K < (K+1)*Q (i+1) := by
      have e := Nat.mul_sub_left_distrib (K+1) (Q (i+1)) 1
      rw [Nat.mul_one] at e
      omega
    have hz' : (N:ℝ)+K < ((K:ℝ)+1)*Q (i+1) := by exact_mod_cast hz
    have hr : 1 ≤ (d:ℝ)*(((K:ℝ)+1)/(N+K)) * Q i := by
      rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hN]
      linarith [mul_le_mul_of_nonneg_left hD (show (0:ℝ) ≤ (K:ℝ)+1 by positivity)]
    linarith [show 0 ≤ (d:ℝ)*s * Q i by positivity]

theorem cost_noise {e : ℝ} (he : 0 ≤ e) {q : ℕ} (hq : q * Real.sqrt e ≤ 1) :
    q*e ≤ Real.sqrt e := by
  have h := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg e)
  rw [mul_assoc,← pow_two, Real.sq_sqrt he, one_mul] at h
  exact h

def pell : ℕ → ℤ × ℕ
  | 0 => (1,1)
  | n+1 => ((pell n).1+2*(pell n).2, (pell n).1.toNat+(pell n).2)

theorem pell_law (i : ℕ) :
    0 < (pell i).2 ∧ ((pell i).2:ℤ) ≤ (pell i).1 ∧ (pell i).1 < 2*(pell i).2 ∧
    ((pell i).1^2 - 2*((pell i).2:ℤ)^2 = 1 ∨ (pell i).1^2 - 2*((pell i).2:ℤ)^2 = -1) := by
  induction i with
  | zero => norm_num [pell]
  | succ i ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    rw [pell]
    dsimp
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    rcases h4 with h|h
    · right; linarith
    · left; linarith

theorem ratio : 1 < Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem pell_approx (i : ℕ) :
    IsCoprime (pell i).1 ((pell i).2:ℤ) ∧
      (pell i).2 * |(pell i).2 * Real.sqrt 2 - (pell i).1| ≤ 1/2 := by
  obtain ⟨h1,h2,_,h4⟩ := pell_law i
  constructor
  · rcases h4 with h|h
    · exact ⟨_,_,show (pell i).1 * (pell i).1 + (-2*(pell i).2:ℤ)*(pell i).2 = 1 by linarith⟩
    · exact ⟨_,_,show -(pell i).1 * (pell i).1 + (2*(pell i).2:ℤ)*(pell i).2 = 1 by linarith⟩
  have hp : ((pell i).2:ℝ) ≤ (pell i).1 := by exact_mod_cast h2
  have hf : |((pell i).2 * Real.sqrt 2 - (pell i).1) * ((pell i).2 * Real.sqrt 2 + (pell i).1)| = 1 := by
    rw [mul_comm,← sq_sub_sq,mul_pow,Real.sq_sqrt (by norm_num)]
    rcases h4 with h|h
    · have he : ((pell i).1:ℝ)^2-2*((pell i).2:ℝ)^2 = 1 := by exact_mod_cast h
      rw [show ((pell i).2:ℝ)^2*2-((pell i).1:ℝ)^2 = -1 by linarith]; norm_num
    · have he : ((pell i).1:ℝ)^2-2*((pell i).2:ℝ)^2 = -1 := by exact_mod_cast h
      rw [show ((pell i).2:ℝ)^2*2-((pell i).1:ℝ)^2 = 1 by linarith]; norm_num
  rw [abs_mul] at hf
  have hs : 2*((pell i).2:ℝ) ≤ |(pell i).2 * Real.sqrt 2 + (pell i).1| :=
    le_trans (by nlinarith [ratio.1,Nat.cast_nonneg (α := ℝ) (pell i).2]) (le_abs_self _)
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg ((pell i).2 * Real.sqrt 2 - (pell i).1))]

theorem sharp_upper {N : ℕ} {e : ℝ} (hn : 0 < N) (he : 0 ≤ e) (ht : e ≤ 1/2) :
    cert (Real.sqrt 2) N e (18/(N+2:ℝ) + 9*Real.sqrt e) := by
  let Q := fun i => (pell i).2
  have hg (i : ℕ) : Q i < Q (i+1) ∧ Q (i+1) ≤ 3*Q i := by
    have := pell_law i
    simp only [Q,pell]
    omega
  obtain ⟨i,hb,hs,hd,_⟩ := cutoff (K := 2) Q rfl (fun i => (hg i).1)
    (fun i => (hg i).2) hn (Real.sqrt_nonneg e) (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  obtain ⟨hc,ha⟩ := pell_approx i
  have hk : Real.sqrt 2 ≤ ((2:ℕ):ℝ) := by simp
  apply weaken (schedule_bound ratio.1 hk he (pell_law i).1 hc (by norm_num : (1:ℝ)/2 ≤ 1) ha hb)
  dsimp [Q] at hs hd
  push_cast at *
  simp only [div_eq_mul_inv] at hd ⊢
  linarith [cost_noise he hs]

end Calibration
