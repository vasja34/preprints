module

public import CubicLifts.Labels
public import CubicLifts.Parameters

/-! A fixed linear measurement of the parities of integral coordinates.
Only the first totient-many entries are supplied. Zero padding at the end
makes it convenient to use the full residue ring as the index type. -/

@[expose] public section
namespace CubicLifts.Binary
open Finset
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

def parities (c d : Level p k × Level p k) (t : Level p k) : ZMod 2 :=
  if t.val < (p^(k+2)).totient then ↑(coordinates p k c d t) else 0

theorem parities_eq (c d : Level p k × Level p k) (t : Level p k) :
    parities c d t = (profile c d t : ZMod 2) - ↑(profile c d (last p k t)) := by
  unfold parities
  split
  · simp [coordinates]
  · next h => rw [last_eq p k (not_lt.mp h), sub_self]

noncomputable def mask (k : ℕ) (r : ZMod p) :
    (Level p k → ZMod 2) →ₗ[ZMod 2] Label p k where
  toFun v := ∑ i : Address p k, v (addressEquiv k r i).val • label i
  map_add' u v := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

theorem erase_background (hp : 5 ≤ p) (b : Fin (p^k) → ZMod 2) :
    (∑ i : Address p k, b i.1 • label i) = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.smul_sum,label_sum hp,smul_zero,sum_const_zero]

theorem mask_value (U : Mark k a) (c : Lifts k a) :
    mask k U.base (parities c.val U.d) =
      label ((addressEquiv k U.base).symm (U.height c)) := by
  obtain ⟨b,hb⟩ := U.unique_parity c
  let e := addressEquiv k U.base
  let bg : Fin (p^k) → ZMod 2 := fun r =>
    b - (profile c.val U.d (last p k (e (r,0)).val) : ZMod 2)
  have eq (i : Address p k) :
      parities c.val U.d (e i).val • label i = bg i.1 • label i +
        (if e.symm (U.height c) = i then label i else 0) := by
    rw [parities_eq,hb]
    simp only [Equiv.symm_apply_eq]
    obtain ⟨r,j⟩ := i
    unfold bg e
    rw [last_shared]
    split
    · rw [add_sub_right_comm,add_smul,one_smul]
    · rw [add_zero,add_zero]
  change (∑ i : Address p k, parities c.val U.d (e i).val • label i) = _
  simp only [eq,sum_add_distrib,erase_background U.hp,zero_add,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem determines (U : Mark k a) {c c' : Lifts k a}
    (he : mask k U.base (parities c.val U.d) = mask k U.base (parities c'.val U.d)) :
    U.height c = U.height c' := by
  rw [mask_value,mask_value] at he
  exact (addressEquiv k U.base).symm.injective (label_injective U.hp he)

theorem linear_record (hp : 5 ≤ p) (hs : smooth a) {d : Level p k × Level p k}
    (hd : primitive d) (hm : 2 ≤ (abscissae a (pairMap (reduce p k) d)).card) :
    ∃ M : (Level p k → ZMod 2) →ₗ[ZMod 2] (Label p k × Label p k),
      Function.Injective (fun c : Lifts k a => M (parities c.val d)) := by
  obtain ⟨U,V,hU,hV,hne,_⟩ := select_marks hp hs hd ((marks_iff _ _).mpr hm)
  refine ⟨(mask k U.base).prod (mask k V.base),?_⟩
  intro c c' h
  apply (U.independent V hne).injective
  refine Prod.ext (determines U ?_) (determines V ?_)
  · rw [hU]
    exact congrArg Prod.fst h
  · rw [hV]
    exact congrArg Prod.snd h

def length (p k : ℕ) := 2*(Width p + Width (p^k))

theorem label_capacity (p k : ℕ) :
    Fintype.card (Label p k × Label p k) = 2^length p k := by
  simp only [Label,Bits,length,Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card,← pow_add,two_mul]

theorem counting_lower {b : ℕ} (f : Lifts k a → Bits b) (h : Function.Injective f) :
    Width (p^(2*(k+1))) ≤ b := by
  have hh := Fintype.card_le_of_injective f h
  simp only [lifts_card,Bits,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hh
  exact Nat.clog_le_of_le_pow hh

theorem overhead (p k : ℕ) [Fact p.Prime] :
    length p k ≤ Width (p^(2*(k+1)))+3 := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have h₁ := Nat.pow_pred_clog_lt_self 2 hp
  have h₂ : 2^(Nat.clog 2 (p^k)).pred ≤ p^k := by
    by_cases he : 1 < p^k
    · exact (Nat.pow_pred_clog_lt_self _ he).le
    have h₀ := pow_pos (Fact.out : Nat.Prime p).pos k
    rw [show p^k = 1 by omega,Nat.clog_one_right]
    decide
  have h₃ := Nat.mul_lt_mul_of_lt_of_le h₁ h₂ (by positivity)
  rw [← pow_add,← pow_succ'] at h₃
  have h₄ := Nat.pow_lt_pow_left h₃ (by decide : (2:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul, Nat.mul_comm (k+1) 2] at h₄
  have h₅ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (h₄.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _))
  unfold length Width
  simp only [Nat.pred_eq_sub_one] at h₅
  omega

end CubicLifts.Binary
