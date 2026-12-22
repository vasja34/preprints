module

public import CubicLifts.Recover
public import CubicLifts.Sketch

/-! An end-to-end decoder. The final equality check distinguishes a
valid short record from a consistent full algebraic observation. -/

@[expose] public section
namespace CubicLifts
open Binary

variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

def lookup (r : ZMod p) (w : Label p k) : Option (Level p k) :=
  let table := List.finRange (p^k) ×ˢ List.finRange p
  (table.find? (fun i => decide (label i = w))).map
    (fun i => (fromDigits k r (joinDigits i)).val)

theorem lookup_label (hp : 5 ≤ p) (r : ZMod p) (i : Address p k) :
    lookup r (label i) = some (addressEquiv k r i).val := by
  unfold lookup
  dsimp only
  cases h : List.find? _ _ with
  | none =>
    have he := List.find?_eq_none.mp h i (List.mem_product.mpr
      ⟨List.mem_finRange _,List.mem_finRange _⟩)
    simp at he
  | some x =>
    have hh := List.find?_some h
    have he : label x = label i := of_decide_eq_true hh
    rw [label_injective hp he]
    rfl

def decode (a : ZMod p × ZMod p) (m : Level p k) (P Q : ZMod p × ZMod p)
    (w : Label p k × Label p k) : Option (Level p k × Level p k) := do
  let d := (-(reduce p k m),(1:ZMod p))
  let t ← lookup (phase d P) w.1
  let u ← lookup (phase d Q) w.2
  return recover a P.1 Q.1 k m t u

noncomputable def record (m : Level p k) (P Q : ZMod p × ZMod p) (v : Level p k → ℤ) :=
  let d := (-(reduce p k m),(1:ZMod p))
  let par : Level p k → ZMod 2 := fun i => ↑(v i)
  (mask k (phase d P) par,mask k (phase d Q) par)

theorem coord_parity (c d : Level p k × Level p k) :
    (fun i => (coordinates p k c d i : ZMod 2)) = parities c d := by
  funext i
  rw [parities_eq,coordinates]
  simp

theorem lookup_height (U : Mark k a) (c : Lifts k a) :
    lookup U.base (mask k U.base (parities c.val U.d)) = some (U.height c).val := by
  rw [mask_value,lookup_label U.hp,Equiv.apply_symm_apply]

variable {m : Level p k} {P Q : ZMod p × ZMod p}

theorem decode_valid (hp : 5 ≤ p) (hs : smooth a)
    (hP : ordinary a (-(reduce p k m),1) P) (hQ : ordinary a (-(reduce p k m),1) Q)
    (hne : P.1 ≠ Q.1) (c : Lifts k a) :
    decode a m P Q (record m P Q (coordinates p k c.val (-m,1))) = some c.val := by
  let d : Level p k × Level p k := (-m,1)
  have hd : pairMap (reduce p k) d = (-(reduce p k m),1) := by simp [pairMap,d]
  let U : Mark k a := ⟨d,P,hp,hs,Or.inr isUnit_one,by rw [hd];exact hP⟩
  let V : Mark k a := ⟨d,Q,hp,hs,Or.inr isUnit_one,by rw [hd];exact hQ⟩
  have h₁ : U.base = phase (-(reduce p k m),1) P := by
    change phase (pairMap (reduce p k) d) P = _; rw [hd]
  have h₂ : V.base = phase (-(reduce p k m),1) Q := by
    change phase (pairMap (reduce p k) d) Q = _; rw [hd]
  simp only [decode,record,coord_parity,← h₁,← h₂]
  have e₁ : lookup U.base (mask k U.base (parities c.val (-m,1))) = some (U.height c).val :=
    lookup_height U c
  have e₂ : lookup V.base (mask k V.base (parities c.val (-m,1))) = some (V.height c).val :=
    lookup_height V c
  rw [e₁,e₂]
  exact congrArg some (recover_correct hp c.property hP hQ hne
    ((U.height c).property.trans h₁) ((V.height c).property.trans h₂)
    (disc_contact (U.point_spec c).2) (disc_contact (V.point_spec c).2))

noncomputable def checked (a : ZMod p × ZMod p) (m : Level p k) (P Q : ZMod p × ZMod p)
    (v : Level p k → ℤ) : Option (Level p k × Level p k) := do
  let z ← decode a m P Q (record m P Q v)
  if pairMap (reduce p k) z = a ∧ coordinates p k z (-m,1) = v then return z else none

theorem checked_iff (hp : 5 ≤ p) (hs : smooth a)
    (hP : ordinary a (-(reduce p k m),1) P) (hQ : ordinary a (-(reduce p k m),1) Q)
    (hne : P.1 ≠ Q.1) (v : Level p k → ℤ) (z : Level p k × Level p k) :
    checked a m P Q v = some z ↔
      pairMap (reduce p k) z = a ∧ coordinates p k z (-m,1) = v := by
  constructor
  · intro h
    unfold checked at h
    cases he : decode a m P Q (record m P Q v) with
    | none => simp [he] at h
    | some t =>
      simp only [he,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      · next ht => cases h; exact ht
      · contradiction
  · rintro ⟨hz,rfl⟩
    have e := decode_valid hp hs hP hQ hne (⟨z,hz⟩ : Lifts k a)
    simp only [checked,e,Option.bind_eq_bind,Option.bind_some,hz,and_self,ite_true]
    rfl

end CubicLifts
