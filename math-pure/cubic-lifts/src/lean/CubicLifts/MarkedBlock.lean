module

public import CubicLifts.LastSquares

/-! At even depth the maximum locates the lift. At odd depth its count
equals the mean of the block. Both tests are invariant under translation
of all entries by the same integer. -/

@[expose] public section
namespace CubicLifts
open Finset
variable {p k r : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

theorem square_count_one (hp : 5 ≤ p) (z : ZMod p) : squareCount z = 1 ↔ z = 0 := by
  rw [squareCount,card_eq_one]
  constructor
  · rintro ⟨x,hx⟩
    have h : ∀ y : ZMod p, y^2 = z ↔ y = x := by
      intro y
      have e := Finset.ext_iff.mp hx y
      simpa using e
    have he := (h x).mpr rfl
    have hn := (h (-x)).mp (by rw [neg_sq,he])
    have ht : x = 0 := by
      apply mul_left_cancel₀ (two_ne hp)
      linear_combination -hn
    rw [← he,ht]; ring
  · rintro rfl
    exact ⟨0,by ext; simp⟩

theorem square_total {u : ZMod p} (hu : u ≠ 0) :
    ∑ i : ZMod p, squareCount (u*i) = p := by
  calc
    _ = ∑ j : ZMod p, squareCount j :=
      sum_equiv (Equiv.mulLeft₀ u hu) (by simp) (by intros; rfl)
    _ = _ := by
      rw [show (∑ j : ZMod p, squareCount j) =
        (univ : Finset (ZMod p)).card from
          (card_eq_sum_card_fiberwise (f := fun i : ZMod p => i^2)
            (fun _ _ => mem_univ _)).symm,card_univ,ZMod.card]

namespace Mark
variable (U : Mark k a) (c : Lifts k a)

noncomputable def line (i : ZMod p) : Level p k := (U.height c).val + digit p k i

@[simp] theorem line_zero : U.line c 0 = (U.height c).val := by simp [line]
@[simp] theorem line_mod (i : ZMod p) : reduce p k (U.line c i) = U.base := by
  simp [line,(U.height c).property]

theorem line_eq (i : ZMod p) : U.line c i = (U.height c).val ↔ i = 0 := by
  rw [line,add_eq_left]
  exact ⟨fun h => digit_injective p k (h.trans (digit_zero p k).symm),by simp_all⟩

theorem even_part (h : k = 2*r) (i : ZMod p) :
    (part (reduce p k) c.val U.d (U.line c i) U.P).card =
      if i = 0 then p^(r+1) else 0 := by
  obtain ⟨u,hu,e⟩ := U.normal_profile
  rw [e _ _ (U.line_mod c i),line,add_sub_cancel_left,digit,mul_left_comm u,
    even_square h,map_mul,map_natCast,ZMod.natCast_zmod_val]
  simp [hu]

theorem even_maximum (h : k = 2*r) (i : ZMod p) (hi : i ≠ 0) :
    profile c.val U.d (U.line c i) < profile c.val U.d (U.line c 0) := by
  rw [U.background_count c (U.line_mod c i),U.background_count c (U.line_mod c 0),
    U.even_part c h,U.even_part c h,ite_eq_right hi,ite_eq_left rfl,add_zero]
  exact Nat.lt_add_of_pos_right (pow_pos (Fact.out : Nat.Prime p).pos _)

theorem odd_part (h : k+1 = 2*r) :
    ∃ v : ZMod p, v ≠ 0 ∧ ∀ i : ZMod p,
      (part (reduce p k) c.val U.d (U.line c i) U.P).card = squareCount (v*i)*p^r := by
  obtain ⟨u,hu,e⟩ := U.normal_profile
  refine ⟨reduce p k u,hu,fun i => ?_⟩
  rw [e _ _ (U.line_mod c i),line,add_sub_cancel_left,digit,mul_left_comm u,
    odd_square h,map_mul,map_natCast,ZMod.natCast_zmod_val]

theorem odd_mean (h : k+1 = 2*r) (i : ZMod p) :
    p * profile c.val U.d (U.line c i) =
      ∑ j : ZMod p, profile c.val U.d (U.line c j) ↔ i = 0 := by
  obtain ⟨v,hv,he⟩ := U.odd_part c h
  have f (j : ZMod p) : profile c.val U.d (U.line c j) = U.background + squareCount (v*j)*p^r :=
    (U.background_count c (U.line_mod c j)).trans (congrArg (U.background+·) (he j))
  simp only [f,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
    ← Finset.sum_mul,square_total hv,mul_add,add_right_inj]
  have hp := (Fact.out : Nat.Prime p).pos
  rw [Nat.mul_right_inj hp.ne',mul_eq_right₀ (pow_ne_zero r hp.ne'),square_count_one U.hp]
  simp [hv]

theorem missing_at_two (U : Mark 0 a) (c : Lifts 0 a) (t : Level p 0) (ht : reduce p 0 t = U.base) :
    (part (reduce p 0) c.val U.d t U.P).card =
      if t = (U.height c).val then p else 0 := by
  obtain ⟨u,hu,e⟩ := U.normal_profile
  rw [e c t ht]
  have hδ : reduce p 0 (t-(U.height c).val) = 0 := by rw [map_sub,ht,(U.height c).property,sub_self]
  have hd : ∃ w, t-(U.height c).val = stride p 0*w := by
    generalize t-(U.height c).val = z at hδ ⊢
    rw [← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff] at hδ
    obtain ⟨w,hw⟩ := hδ
    exact ⟨w,by rw [stride,pow_one,← Nat.cast_mul,← hw,ZMod.natCast_zmod_val]⟩
  obtain ⟨w,hw⟩ := hd
  have h₀ : t = (U.height c).val ↔ reduce p 0 w = 0 := by
    rw [← sub_eq_zero,hw]
    exact ⟨fun h => by rw [← map_zero (reduce p 0),← stride_cancel,mul_zero,h],stride_kills p 0⟩
  rw [hw,mul_left_comm u,even_square (r := 0) rfl,map_mul,pow_one]
  simp only [mul_eq_zero,hu,false_or,h₀]

end Mark
end CubicLifts
