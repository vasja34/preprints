module

public import LocalHilbert.Binary

/-! Count binary rank-one projections which reverse a prescribed character. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
open scoped Classical
variable {k : ℕ}

def sign (s : Bit) : ℝ := if s = 0 then 1 else -1
def hit (s : Bit) : ℝ := if s = 0 then 0 else 1

@[simp] theorem sign_zero : sign 0 = 1 := ite_eq_left rfl
@[simp] theorem sign_one : sign 1 = -1 := ite_eq_right one_ne_zero
@[simp] theorem hit_zero : hit 0 = 0 := ite_eq_left rfl
@[simp] theorem hit_one : hit 1 = 1 := ite_eq_right one_ne_zero

theorem sign_add (s t : Bit) : sign (s+t) = sign s * sign t := by
  rcases bit_cases s with rfl|rfl <;> rcases bit_cases t with rfl|rfl <;>
    simp [char_two (1 : Bit)]

theorem sign_sq (s : Bit) : sign s * sign s = 1 := by rw [←sign_add,char_two,sign_zero]

theorem hit_sign (s : Bit) : hit s = (1-sign s)/2 := by
  rcases bit_cases s with rfl|rfl <;> norm_num

theorem hit_product (s t : Bit) :
    hit s * hit t = (1-sign s-sign t+sign (s+t))/4 := by
  rw [hit_sign,hit_sign,sign_add]
  ring

theorem sum_sign (u : Vec k) :
    ∑ v : Form k, sign (v u) = if u = 0 then size k else 0 := by
  split_ifs with h
  · subst u
    simp [form_card,size]
  obtain ⟨v,hv⟩ := detected h
  have hs := Equiv.sum_comp (Equiv.addRight v) (fun w : Form k => sign (w u))
  simp only [Equiv.coe_addRight,LinearMap.add_apply,hv,sign_add,sign_one,mul_neg_one,
    sum_neg_distrib] at hs
  linarith

def nullSize (B : Mat k) : ℝ := ∑ u, if B u = 0 then 1 else 0

theorem null_pow (B : Mat k) : nullSize B = 2 ^ finrank Bit (LinearMap.ker B) := by
  let _ : Fintype (LinearMap.ker B) := Fintype.ofFinite _
  have hx := Module.card_eq_pow_finrank (K := Bit) (V := LinearMap.ker B)
  rw [Fintype.card_subtype (fun x => x ∈ LinearMap.ker B)] at hx
  simp only [LinearMap.mem_ker,Bit,ZMod.card] at hx
  rw [nullSize,sum_boole]
  exact_mod_cast hx

theorem null_pos (B : Mat k) : 1 ≤ nullSize B := by
  rw [null_pow]
  exact one_le_pow₀ (by norm_num)

theorem dimensions (B : Mat k) : rank B + finrank Bit (LinearMap.ker B) = k := by
  rw [rank,LinearMap.finrank_range_add_finrank_ker]
  simp [Vec]

theorem rank_null (B : Mat k) : 2^rank B * nullSize B = size k := by
  rw [null_pow,← pow_add,dimensions,size]

theorem null_id (k : ℕ) : nullSize (1 : Mat k) = 1 := by
  simp [nullSize]

theorem null_zero (k : ℕ) : nullSize (0 : Mat k) = size k := by
  simp [nullSize,size]

/-- Fixed vectors of a nonzero rank-one operator over the two-element field. -/
theorem fixed_one {B : Mat k} (h : rank B = 1) :
    nullSize (1+B) = 1 + hit (tr B) := by
  obtain ⟨u,v,hu,_,rfl⟩ := split_one h
  rw [tr_dyad,nullSize]
  have eq (x : Vec k) :
      (if (1+dyad u v : Mat k) x = 0 then (1:ℝ) else 0) =
      (if x = 0 then 1 else 0) + (if x = u then hit (v u) else 0) := by
    rw [LinearMap.add_apply,one_apply_eq_self,act]
    by_cases h₀ : x = 0
    · simp [h₀,hu.symm]
    by_cases hx : x = u
    · subst x
      rcases bit_cases (v u) with hv|hv <;> simp [hv,hu,char_two]
    have hn : x + u ≠ 0 := fun e => hx ((eq_neg_of_add_eq_zero_left e).trans (neg_vec _))
    rcases bit_cases (v x) with he|he <;> simp [he,h₀,hx,hn]
  simp_rw [eq]
  rw [sum_add_distrib]
  simp

theorem odd_null {B : Mat k} (hb : tr B = 1) :
    nullSize B - nullSize (1+B) ≤ size k / 2 - 2 := by
  have hn : rank B ≠ 0 := by
    intro h
    rw [(rank_zero _).mp h,tr,map_zero] at hb
    exact zero_ne_one hb
  have h := rank_null B
  by_cases ho : rank B = 1
  · rw [fixed_one ho,hb,hit_one]
    rw [ho,pow_one] at h
    linarith
  have hf : (2:ℝ)^2 ≤ 2^rank B := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith [null_pos B,null_pos (1+B)]

end LocalHilbert
