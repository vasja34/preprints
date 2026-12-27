module

public import LocalHilbert.Bipartite

/-! A comparison with the known optimal finite distortion.
The short edge normalization fixes the choice of scale. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset
open scoped Classical
variable {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem fraction_bound {j : ℕ} (h : j ≤ k) :
    (j:ℝ)*(1-1/size k) ≤ (k:ℝ)*(1-1/size j) := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have he : size (m+1) = size m * 2 := pow_succ _ _
    have hs : (1:ℝ)+j ≤ size j := by
      simpa [size,one_add_one_eq_two] using one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) j
    have hp := size_pos j
    have hq := size_pos m
    have hl : size j ≤ size m := pow_le_pow_right₀ (by norm_num) hm
    have ht : (j:ℝ)/(size m*2) ≤ 1-1/size j := by
      calc
        _ ≤ (j:ℝ)/size j := div_le_div_of_nonneg_left (by positivity) hp (by linarith)
        _ ≤ _ := by field_simp; linarith
    rw [he,Nat.cast_add,Nat.cast_one]
    have hi : (j:ℝ)*(1-1/(size m*2)) =
        j*(1-1/size m) + j/(size m*2) := by field_simp; ring
    linarith only [ih,ht,hi]

def loss (k : ℕ) := k / (2*(1-1/size k))

theorem denom_pos (hk : 0 < k) : 0 < 2*(1-1/size k) := by
  have h₁ : 1 < size k := by linarith [size_two hk]
  have h₂ : 1/size k < 1 := (div_lt_one (size_pos k)).mpr h₁
  linarith

theorem upper (hk : 0 < k) (A B : Mat k) :
    dist (graph A) (graph B)^2 ≤ rank (A-B) ∧
      (rank (A-B) : ℝ) ≤ loss k * dist (graph A) (graph B)^2 := by
  rw [graph_distance]
  let j := rank (A-B)
  have hh : j ≤ k := Nat.le.intro (dimensions (A-B))
  constructor
  · by_cases hz : j = 0
    · change 2*(1-1/size j) ≤ (j:ℝ)
      norm_num [hz,size]
    have h := fraction_bound (k:=j) (j:=1) (by omega)
    norm_num [size] at h
    unfold size
    change 2*(1-1/(2:ℝ)^j) ≤ (j:ℝ)
    rw [one_div]
    linarith
  · rw [loss,div_mul_eq_mul_div,le_div_iff₀ (denom_pos hk)]
    linarith only [fraction_bound hh]

theorem lower (hk : 0 < k) {f : Mat k → H} (hf : Short f 1)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A B, (rank (A-B) : ℝ) ≤ c*dist (f A) (f B)^2) :
    loss k ≤ c := by
  obtain ⟨T,hT,_⟩ := at_divisor hk (dvd_refl k)
  let R := GaloisField 2 k
  let n : ℝ := Fintype.card (Mat k)
  have hlo : (width R-1) * n * k ≤ c * ∑ a, energy f (T a) := by
    rw [←nz_sum, sum_mul,sum_mul,mul_sum]
    apply sum_le_sum
    intro a _
    by_cases ha : a=0
    · simp [ha,nz,energy]
    have hb (B) := h (B+T a) B
    simp_rw [add_sub_cancel_left,free_one hT ha] at hb
    rw [nz,ite_eq_right ha,one_mul,energy,mul_sum]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun B _ => hb B)
  have he := hlo.trans (mul_le_mul_of_nonneg_left (family_mean hT hf) hc)
  rw [at_maximum hk,mul_one,mul_left_comm c] at he
  have hw : 0 < width R - 1 := by linarith [width_two R]
  have hn : 0 < n := by unfold n; positivity
  have ht := le_of_mul_le_mul_left he (mul_pos hw hn)
  rw [loss,div_le_iff₀ (denom_pos hk)]
  exact ht

end LocalHilbert
