module

public import CubicLifts.Criterion

/-! Exact sizes of the parameter fibres. Within a marked residue class
we index positions by a lower block and a last digit. -/

@[expose] public section
namespace CubicLifts

variable {p k : ℕ} [Fact p.Prime]

abbrev Above (k : ℕ) (r : ZMod p) := {t : Level p k // reduce p k t = r}

theorem digit_bound {a b x y : ℕ} (hx : x < a) (hy : y < b) : x+a*y < a*b := by
  have he := Nat.mul_le_mul_left a hy
  rw [Nat.mul_succ] at he
  omega

def fromDigits (k : ℕ) (r : ZMod p) (i : Fin (p^(k+1))) : Above k r :=
  ⟨↑(r.val+p*i.val), by
    rw [map_natCast,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero (ZMod p) p,zero_mul,add_zero,
      ZMod.natCast_zmod_val]⟩

theorem fromDigits_val (r : ZMod p) (i : Fin (p^(k+1))) :
    (fromDigits k r i).val.val = r.val+p*i.val := by
  apply ZMod.val_natCast_of_lt
  exact (digit_bound r.val_lt i.isLt).trans_eq (pow_succ' _ (k+1)).symm

theorem fromDigits_bijective (k : ℕ) (r : ZMod p) : Function.Bijective (fromDigits k r) := by
  constructor
  · intro i j e
    have h := congrArg (fun t : Above k r => t.val.val) e
    simp only [fromDigits_val,add_right_inj] at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Fact.out : Nat.Prime p).pos h)
  · intro t
    have e : t.val.val % p = r.val := by
      have h := t.property
      rw [← ZMod.natCast_zmod_val t.val,map_natCast] at h
      exact (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val h)
    have h : t.val.val / p < p^(k+1) := by
      rw [Nat.div_lt_iff_lt_mul (Fact.out : Nat.Prime p).pos,← pow_succ]
      exact t.val.val_lt
    refine ⟨⟨_,h⟩,Subtype.ext (ZMod.val_injective _ ?_)⟩
    rw [fromDigits_val,← e]; exact Nat.mod_add_div _ _

noncomputable def digitsEquiv (k : ℕ) (r : ZMod p) : Fin (p^(k+1)) ≃ Above k r :=
  Equiv.ofBijective _ (fromDigits_bijective k r)

theorem above_card (k : ℕ) (r : ZMod p) : Fintype.card (Above k r) = p^(k+1) := by
  rw [← Fintype.card_congr (digitsEquiv k r),Fintype.card_fin]

def splitEquiv (k : ℕ) (a : ZMod p × ZMod p) : Lifts k a ≃ Above k a.1 × Above k a.2 where
  toFun c := (⟨c.val.1,congrArg Prod.fst c.property⟩,⟨c.val.2,congrArg Prod.snd c.property⟩)
  invFun v := ⟨(v.1.val,v.2.val),Prod.ext v.1.property v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem lifts_card (k : ℕ) (a : ZMod p × ZMod p) : Fintype.card (Lifts k a) = p^(2*(k+1)) := by
  rw [Fintype.card_congr (splitEquiv k a),Fintype.card_prod,above_card,above_card,
    two_mul,← pow_add]

abbrev Address (p k : ℕ) := Fin (p^k) × Fin p

def joinDigits (a : Address p k) : Fin (p^(k+1)) :=
  ⟨a.1.val + p^k*a.2.val,by rw [pow_succ]; exact digit_bound a.1.isLt a.2.isLt⟩

theorem join_bijective (p k : ℕ) [Fact p.Prime] : Function.Bijective (joinDigits (p := p) (k := k)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by
    simp only [Address,Fintype.card_prod,Fintype.card_fin,pow_succ]⟩
  intro i j e
  have h := congrArg Fin.val e
  change i.1.val+p^k*i.2.val = j.1.val+p^k*j.2.val at h
  have h' := congrArg (· % (p^k)) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.1.isLt,Nat.mod_eq_of_lt j.1.isLt] at h'
  rw [h'] at h
  exact Prod.ext (Fin.ext h') (Fin.ext (Nat.eq_of_mul_eq_mul_left
    (pow_pos (Fact.out : Nat.Prime p).pos _) (Nat.add_left_cancel h)))

noncomputable def addressEquiv (k : ℕ) (r : ZMod p) : Address p k ≃ Above k r :=
  (Equiv.ofBijective _ (join_bijective p k)).trans (digitsEquiv k r)

theorem last_shared (k : ℕ) (r : ZMod p) (i : Fin (p^k)) (j : Fin p) :
    last p k (addressEquiv k r (i,j)).val = last p k (addressEquiv k r (i,0)).val := by
  have e (u : Fin p) : lower p k (addressEquiv k r (i,u)).val =
      ↑(r.val+p*i.val : ℕ) := by
    change lower p k (↑(r.val+p*(i.val+p^k*u.val) : ℕ)) = _
    rw [map_natCast,Nat.mul_add,← Nat.mul_assoc,← pow_succ',← Nat.add_assoc,
      Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero _ (p^(k+1)),zero_mul,add_zero]
  simp only [last,e]

end CubicLifts
