module

public import CubicLifts.Models

/-! The fixed-point calculation needed for the independent orbit count. -/

@[expose] public section
namespace CubicLifts
open Finset MulAction
variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}

theorem fixed_both (hp : 5 ≤ p) (ha : g.val^4 = 1) (hb : g.val^6 = 1) :
    Nat.card (fixedBy (Model p) g) = p*(p-1) := by
  let e : fixedBy (Model p) g ≃ Model p :=
    { toFun := fun c => c.val
      invFun := fun c => ⟨c,(fixed_iff g c).mpr ⟨Or.inl ha,Or.inl hb⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,smooth_count hp]

theorem origin_excluded (c : Model p) (h₁ : c.val.1 = 0) (h₂ : c.val.2 = 0) : False := by
  apply c.property
  rw [h₁,h₂]; ring

theorem fixed_four (hp : 5 ≤ p) (ha : g.val^4 = 1) (hb : g.val^6 ≠ 1) :
    Nat.card (fixedBy (Model p) g) = p-1 := by
  have h (c : fixedBy (Model p) g) : c.val.val.2 = 0 :=
    ((fixed_iff g _).mp c.property).2.resolve_left hb
  have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2^2 by ring]; exact pow_ne_zero _ (two_ne hp)
  let e : fixedBy (Model p) g ≃ (ZMod p)ˣ :=
    { toFun := fun c => Units.mk0 c.val.val.1 (fun hh => origin_excluded c.val hh (h c))
      invFun := fun u => ⟨⟨(u.val,0),by simp [smooth,h4]⟩,
        (fixed_iff g _).mpr ⟨Or.inl ha,Or.inr rfl⟩⟩
      left_inv := fun c => Subtype.ext (Subtype.ext (Prod.ext rfl (h c).symm))
      right_inv := fun _ => Units.ext rfl }
  rw [Nat.card_congr e,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]

theorem fixed_six (hp : 5 ≤ p) (ha : g.val^4 ≠ 1) (hb : g.val^6 = 1) :
    Nat.card (fixedBy (Model p) g) = p-1 := by
  have h (c : fixedBy (Model p) g) : c.val.val.1 = 0 :=
    ((fixed_iff g _).mp c.property).1.resolve_left ha
  have h27 : (27 : ZMod p) ≠ 0 := by
    rw [show (27:ZMod p) = 3^3 by ring]; exact pow_ne_zero _ (three_ne hp)
  let e : fixedBy (Model p) g ≃ (ZMod p)ˣ :=
    { toFun := fun c => Units.mk0 c.val.val.2 (origin_excluded c.val (h c))
      invFun := fun u => ⟨⟨(0,u.val),by simp [smooth,h27]⟩,
        (fixed_iff g _).mpr ⟨Or.inr rfl,Or.inl hb⟩⟩
      left_inv := fun c => Subtype.ext (Subtype.ext (Prod.ext (h c).symm rfl))
      right_inv := fun _ => Units.ext rfl }
  rw [Nat.card_congr e,Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]

theorem fixed_neither (ha : g.val^4 ≠ 1) (hb : g.val^6 ≠ 1) :
    Nat.card (fixedBy (Model p) g) = 0 := by
  have : IsEmpty (fixedBy (Model p) g) := ⟨fun c => by
    obtain ⟨h₁,h₂⟩ := (fixed_iff g _).mp c.property
    exact origin_excluded c.val (h₁.resolve_left ha) (h₂.resolve_left hb)⟩
  simp

def fixedWeight (p i : ℕ) :=
  if i^4%p = 1 then (if i^6%p = 1 then p else 1) else (if i^6%p = 1 then 1 else 0)

theorem fixed_size (hp : 5 ≤ p) (g : (ZMod p)ˣ) :
    Nat.card (fixedBy (Model p) g) = fixedWeight p g.val.val * (p-1) := by
  have hc (d : ℕ) : g.val.val^d%p = 1 ↔ g.val^d = 1 := by
    rw [← ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val,
      ← ZMod.val_one (n := p), (ZMod.val_injective _).eq_iff]
  simp only [fixedWeight,hc]
  split <;> split
  · exact fixed_both hp ‹_› ‹_›
  · rw [one_mul]; exact fixed_four hp ‹_› ‹_›
  · rw [one_mul]; exact fixed_six hp ‹_› ‹_›
  · rw [zero_mul]; exact fixed_neither ‹_› ‹_›

end CubicLifts
