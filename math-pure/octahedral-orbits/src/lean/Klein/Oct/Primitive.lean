import Klein.Oct.Central

/-! Maximality from the three prime factors of the index. -/
namespace Klein.Oct
open MulAction
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def uniqueCount (p k : ℕ) : Bool :=
  allI (n:=k+1) fun i => decide (i.val ∣ k → Nat.ModEq p i.val 1 → i.val = 1)

theorem exclude {B : Subgroup G} (h : H ≤ B) (p k : ℕ)
    (hp : Nat.Prime p) (big : 2 < p) (nk : ¬p ∣ k) (t : uniqueCount p k = true)
    (e : Nat.card B = p*k) : False := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let Q : Sylow p B := Classical.choice (Sylow.nonempty)
  let P := Q.toSubgroup
  have cp : Nat.card P = p := by
    have kn : k ≠ 0 := fun f => nk (f ▸ dvd_zero p)
    rw [show P = Q.toSubgroup from rfl, Sylow.card_eq_multiplicity,e,
      Nat.factorization_mul hp.ne_zero kn]
    simp [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd nk]
  have ind : P.index = k := by
    have u := P.card_mul_index
    rw [cp,e] at u
    exact Nat.eq_of_mul_eq_mul_left hp.pos u
  have count : Nat.card (Sylow p B) = 1 := by
    have dvd : Nat.card (Sylow p B) ∣ k := ind ▸ (Q.card_dvd_index : _ ∣ P.index)
    have hk : k > 0 := Nat.pos_of_ne_zero (fun f => nk (f ▸ dvd_zero p))
    let i : Fin (k+1) := ⟨Nat.card (Sylow p B),Nat.lt_succ_of_le (Nat.le_of_dvd hk dvd)⟩
    exact of_decide_eq_true (all_iff.mp t i) dvd (card_sylow_modEq_one p B)
  let : Subsingleton (Sylow p B) := (Nat.card_eq_one_iff_unique.mp count).1
  let : P.Normal := Q.normal_of_subsingleton
  let : IsCyclic P := isCyclic_of_prime_card cp
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=P)
  have u := orderOf_dvd_of_pow_eq_one (show x^2 = 1 by rw [sq]; exact no_large_normal h x)
  rw [hx,cp] at u
  exact big.not_ge (Nat.le_of_dvd (by decide) u)

theorem split_factor {m p k : ℕ} (hp : Nat.Prime p) (h : m ∣ p*k) :
    m ∣ k ∨ ∃ r, m = p*r ∧ r ∣ k := by
  by_cases e : p ∣ m
  · obtain ⟨r,rfl⟩ := e
    exact .inr ⟨r,rfl,Nat.dvd_of_mul_dvd_mul_left hp.pos h⟩
  · exact .inl ((hp.coprime_iff_not_dvd.mpr e).symm.dvd_of_dvd_mul_left h)

theorem possible {m : ℕ} (h : m ∣ 215731) :
    m = 1 ∨ m = 29 ∨ m = 43 ∨ m = 173 ∨ m = 29*43 ∨ m = 29*173 ∨
      m = 43*173 ∨ m = 215731 := by
  have hp : Nat.Prime 29 := by decide +kernel
  have hq : Nat.Prime 43 := by decide +kernel
  have hs : Nat.Prime 173 := by decide +kernel
  have a {d : ℕ} (hd : d ∣ 43*173) : d = 1 ∨ d = 43 ∨ d = 173 ∨ d = 43*173 := by
    rcases split_factor hq hd with l | ⟨u,rfl,hu⟩
    · rcases (Nat.dvd_prime hs).mp l with rfl|rfl <;> decide
    · rcases (Nat.dvd_prime hs).mp hu with rfl|rfl <;> decide
  change m ∣ 29 * (43 * 173) at h
  rcases split_factor hp h with l | ⟨u,rfl,hu⟩
  · rcases a l with rfl|rfl|rfl|rfl <;> decide
  · rcases a hu with rfl|rfl|rfl|rfl <;> decide

theorem maximal : IsCoatom H := by
  constructor
  · intro h
    have u := card_H
    rw [h,Subgroup.card_top,card_group] at u
    contradiction
  intro B h
  have e := Subgroup.card_dvd_of_le h.le
  rw [card_H] at e
  obtain ⟨m,hm⟩ := e
  have l := B.card_subgroup_dvd_card
  rw [hm,card_group] at l
  change 24*m ∣ 24*215731 at l
  have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 24) l
  rcases possible div with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (h.ne (Subgroup.eq_of_le_of_card_ge h.le (by rw [card_H,hm])))
  · exact False.elim (exclude h.le 29 24 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hm)
  · exact False.elim (exclude h.le 43 24 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hm)
  · exact False.elim (exclude h.le 173 24 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hm)
  · exact False.elim (exclude h.le 29 1032 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hm)
  · exact False.elim (exclude h.le 29 4152 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hm)
  · exact False.elim (exclude h.le 173 1032 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hm)
  · exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top,card_group,hm])

theorem primitive : IsPreprimitive G X := by
  rw [← isCoatom_stabilizer_iff_preprimitive G base]
  exact (show stabilizer G base = H from stabilizer_quotient H).symm ▸ maximal

end Klein.Oct
