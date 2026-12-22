module

public import Mathlib

@[expose] public section

/-! The finite control has its own carrier. Its proof uses the image generator. -/

noncomputable section
namespace BeyondFixedMarks.Cyclic

def action (m : ℕ) (z : ℤ) := AddMonoidHom.mulLeft (z : ZMod m)

theorem generated (m : ℕ) [NeZero m] (z : ℤ) :
    (action m z).range = AddSubgroup.zmultiples (z : ZMod m) := by
  ext a
  rw [AddMonoidHom.mem_range,AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x.val,?_⟩
    change (x.val : ℤ) • (z : ZMod m) = (z : ZMod m) * x
    rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm]
  · rintro ⟨k,rfl⟩
    exact ⟨k,show (z : ZMod m) * k = k • (z : ZMod m) by rw [zsmul_eq_mul,mul_comm]⟩

theorem image_count (m : ℕ) [NeZero m] (z : ℤ) :
    Nat.card (action m z).range = m / m.gcd z.natAbs := by
  rw [generated,Nat.card_zmultiples,← ZMod.addOrderOf_coe _ (NeZero.ne m)]
  rcases le_total 0 z with h|h
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,addOrderOf_neg]

theorem two_counts (m : ℕ) [NeZero m] (z : ℤ) :
    Nat.card (action m z).ker = m.gcd z.natAbs ∧
    (action m z).range.index = m.gcd z.natAbs := by
  let f := action m z
  have a : Nat.card (ZMod m) = m := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have b : f.ker.index = Nat.card f.range :=
    f.ker.index_eq_card.trans (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv)
  have c : Nat.card f.range * (m.gcd z.natAbs) = m := by
    rw [image_count, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have d := f.ker.index_mul_card
  rw [b] at d
  exact ⟨Nat.eq_of_mul_eq_mul_left Nat.card_pos (d.trans (a.trans c.symm)),
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (f.range.card_mul_index.trans (a.trans c.symm))⟩

theorem divisor (p : Nat.Primes) (d : ℕ) {z : ℤ} (h : z ≠ 0) :
    (p.val ^ d).gcd z.natAbs = p.val ^ min (padicValInt p.val z) d := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have v (k : ℕ) : p.val^k ∣ z.natAbs ↔ k ≤ padicValInt p.val z := by
    rw [multiplicity_dvd_iff,or_iff_right (Int.natAbs_ne_zero.mpr h)]
    rfl
  apply Nat.dvd_antisymm
  · obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow p.property).mp
      (Nat.gcd_dvd_left (p.val^d) z.natAbs)
    have l := Nat.gcd_dvd_right (p.val^d) z.natAbs
    rw [e] at l ⊢
    exact Nat.pow_dvd_pow _ (le_min ((v _).mp l) hk)
  · exact Nat.dvd_gcd (Nat.pow_dvd_pow _ (min_le_right _ _)) ((v _).mpr (min_le_left _ _))

theorem cyclic (p : Nat.Primes) (d : ℕ) {z : ℤ} (h : z ≠ 0) :
    let a := action (p.val^d) z
    Nat.card a.ker = p.val ^ min (padicValInt p.val z) d ∧
    a.range.index = p.val ^ min (padicValInt p.val z) d := by
  let _ : NeZero (p.val ^ d) := ⟨pow_ne_zero d p.property.ne_zero⟩
  rw [← divisor p d h]
  exact two_counts _ _

end BeyondFixedMarks.Cyclic
