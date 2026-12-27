module

public import FourChannels.Separation

@[expose] public section
noncomputable section

namespace FourChannels
open Finset Kind
variable {D : Type} [Fintype D] [DecidableEq D] {T : Table D} {L r : ℝ}

def Near (T : Table D) (R : ℝ) : Prop := ∃ e, ∀ x, ‖T x - standard D e x‖ ≤ R

def weight (d : ℕ) : Kind → ℝ
  | identity | dephase => 1
  | mixed | uniform => (d : ℝ)⁻¹

theorem standard_on {e : Kind} {x : Quad D} (h : shape e x) :
    standard D e x = (weight (Fintype.card D) e : ℂ) := by
  cases e <;> simp [shape] at h <;> simp [standard,weight,h]

theorem standard_off {e : Kind} {x : Quad D} (h : ¬ shape e x) :
    standard D e x = 0 := by
  cases e <;> simp only [shape] at h <;> simp only [standard, ite_eq_right h]

theorem close_weight (h : Channel T) (hd : 2 ≤ Fintype.card D) (hr : 0 ≤ r) (z : D)
    (u : Rounded T L r ‖T (.const z)‖) {e : Kind}
    (he : ∀ x, kept T r x ↔ shape e x) :
    |‖T (.const z)‖ - weight (Fintype.card D) e| ≤ ((Fintype.card D : ℝ) - 1) * r := by
  have hD : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hd
  let s := ‖T (.const z)‖
  let f (a : D) := ‖T (.diag a z)‖
  have hf : ∑ a, f a = 1 := h.total z
  have sparse (h0 : ∀ a, a ≠ z → f a ≤ r) : |s - 1| ≤ ((Fintype.card D : ℝ)-1)*r := by
    have h1 : s ≤ 1 := h.diag_le z z
    have h2 : ∑ a ∈ univ.erase z, f a ≤ ∑ _a ∈ univ.erase z, r :=
      sum_le_sum fun a ha => h0 a (mem_erase.mp ha).1
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ z), card_univ,
      Nat.cast_sub (by omega), Nat.cast_one] at h2
    have h3 := sum_erase_add _ f (mem_univ z)
    rw [hf,show f z = s from rfl] at h3
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith
  have full (h0 : ∀ a, kept T r (.diag a z)) :
      |s - (Fintype.card D : ℝ)⁻¹| ≤ ((Fintype.card D : ℝ)-1)*r := by
    have h1 (a : D) : ‖s - f a‖ ≤ r := by
      have h2 := u.good (h0 a)
      rw [h.diagonal a z, ← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev] at h2
      exact h2
    have h2 := (norm_sum_le univ (fun a => s - f a)).trans
      (sum_le_sum (g := fun _ => r) fun a _ => h1 a)
    rw [sum_sub_distrib,hf,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
      Real.norm_eq_abs] at h2
    have h3 : 0 < (Fintype.card D : ℝ) := by linarith
    apply le_trans (b := r) _ (by nlinarith)
    apply le_of_mul_le_mul_left _ h3
    rw [← abs_of_pos h3, ← abs_mul]
    rw [abs_of_pos h3, mul_sub, mul_inv_cancel₀ h3.ne']
    exact h2
  have ha (a : D) (hn : a ≠ z) (v : ¬ shape e (.diag a z)) : f a ≤ r :=
    le_of_not_gt (mt (he _).mp v)
  cases e
  · exact sparse fun a hn => ha a hn (by simp [shape,Quad.diag,hn])
  · exact sparse fun a hn => ha a hn (by simp [shape,Quad.diag,hn])
  · exact full fun a => (he _).mpr (by simp [shape,Quad.diag])
  · exact full fun a => (he _).mpr (by simp [shape,Quad.diag])

theorem normalize (h : Channel T) (hd : 2 ≤ Fintype.card D) (hr : 0 ≤ r)
    {z w : D} (hz : z ≠ w) (u : Rounded T L r ‖T (.const z)‖)
    (p : SupportRule (kept T r)) :
    Near T ((Fintype.card D : ℝ)*r) := by
  obtain ⟨e,he⟩ := p.classify hz
  have hw := close_weight h hd hr z u he
  refine ⟨e,fun x => ?_⟩
  by_cases hx : shape e x
  · rw [standard_on hx]
    have ht := u.good ((he x).mpr hx)
    have hh := norm_add_le (T x - (‖T (.const z)‖ : ℂ))
      ((‖T (.const z)‖ : ℂ) - (weight (Fintype.card D) e : ℂ))
    rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
    linarith
  · rw [standard_off hx, sub_zero]
    have f : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hd
    exact (le_of_not_gt (mt (he _).mp hx)).trans (by nlinarith)

theorem near_zero : Near T 0 ↔ Listed T := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,funext fun x => sub_eq_zero.mp (norm_le_zero_iff.mp (h x))⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e,by simp⟩

end FourChannels
