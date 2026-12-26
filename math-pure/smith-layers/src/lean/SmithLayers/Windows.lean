module

public import SmithLayers.TagRows

@[expose] public section

noncomputable section
namespace SmithLayers.Equal

open Finset SmithLayers.Integral SmithLayers.Tensor
variable {a b c d e n j k m : ℕ} {T : Mask}

abbrev Vector (n : ℕ) := Word (Sites n) → ℤ
abbrev Family := Mask → ℕ → ℤ

def evaluated (c e : ℕ) (x : Family) (T : Mask) :=
  value (c - T.card) (x T) (e - T.card)

def synth (n c : ℕ) (x : Family) (R : Mask) :=
  testSum n c (evaluated c R.card x) R

def middle (n a b : ℕ) (R : Mask) := R ⊆ range n ∧ a < R.card ∧ b < n - R.card

def bands (n a b c : ℕ) : AddSubgroup (Vector n) where
  carrier := {f | ∃ x : Family, ∀ R, middle n a b R → f (bits R) = synth n c x R}
  zero_mem' := by
    refine ⟨0,fun R _ => ?_⟩
    simp [synth,evaluated,value,testSum]
  add_mem' := by
    rintro f g ⟨x,h⟩ ⟨y,e⟩
    refine ⟨x+y,fun R r => ?_⟩
    rw [Pi.add_apply,h R r,e R r,synth,synth,synth,testSum,testSum,testSum,← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    simp [evaluated,value,mul_add,sum_add_distrib,ite_add_zero]
  neg_mem' := by
    rintro f ⟨x,h⟩
    refine ⟨-x,fun R r => ?_⟩
    rw [Pi.neg_apply,h R r]
    simp [synth,evaluated,value,testSum,sum_neg_distrib]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun T _ => by split <;> simp

theorem divide_tag {m : ℤ} (s : c ≤ a) (t : c ≤ b)
    (x : Family) (h : ∀ R, middle n a b R → m ∣ synth n c x R) (T : Mask)
    (v : T ∈ tags n c) :
    ∃ z : ℕ → ℤ, ∀ e, a < e → b < n-e →
      evaluated c e x T = m * value (c-T.card) z (e-T.card) := by
  have tc := (is_tag.mp v).2.2
  have u (i : ℕ) (hi : i < (n-b)-(a+1)) :
      m ∣ value (c-T.card) (x T) (a+1-T.card+i) := by
    let e := a+1+i
    have w (R) (r : R ∈ layer n e) : m ∣ testSum n c (evaluated c e x) R := by
      obtain ⟨p,q⟩ := mem_powersetCard.mp r
      have f := h R ⟨p,by unfold e at *;omega,by unfold e at *;omega⟩
      rwa [synth,q] at f
    have f := test_dvd (d:=e) (by unfold e;omega) (by unfold e;omega) _ w T v
    unfold evaluated at f
    rwa [show e - T.card = a+1-T.card+i by unfold e; omega] at f
  obtain ⟨z,hz⟩ := divide_window _ _ _ _ _ u
  refine ⟨z,fun e hi hk => ?_⟩
  have e' := hz (e-(a+1)) (by omega)
  rwa [show a+1-T.card+(e-(a+1)) = e-T.card by omega] at e'

theorem primitive_band (s : c ≤ a) (t : c ≤ b) : Primitive (bands n a b c) := by
  intro f w
  obtain ⟨m,h,⟨x,k⟩⟩ := (sat_iff _ _).mp w
  have d (R) (r : middle n a b R) : m ∣ synth n c x R := ⟨f (bits R),(k R r).symm⟩
  choose! z u using divide_tag s t x d
  refine ⟨z,fun R r => ?_⟩
  apply mul_left_cancel₀ h
  rw [← smul_eq_mul,← Pi.smul_apply,k R r,synth,synth,testSum,testSum]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [u T hT _ r.2.1 r.2.2]
  split <;> simp [evaluated]

end SmithLayers.Equal
