module

public import CubicLifts.FixedPoints
public import CubicLifts.Range

/-! A separate check on the size and meaning of the two finite counts.
The table used for the mathematical proof can repeat representatives. -/

@[expose] public section
namespace CubicLifts
open Finset MulAction

def tally (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tally p i + fixedWeight p (i+1)

theorem tally_sum (p n : ℕ) : tally p n = ∑ i ∈ range n, fixedWeight p (i+1) := by
  induction n with
  | zero => simp [tally]
  | succ i ih => rw [tally,ih,sum_range_succ]

theorem tally_units {p : ℕ} [Fact p.Prime] :
    tally p (p-1) = ∑ g : (ZMod p)ˣ, fixedWeight p g.val.val := by
  rw [tally_sum]
  symm
  have hv (g : (ZMod p)ˣ) : 0 < g.val.val :=
    Nat.pos_of_ne_zero (fun h => g.ne_zero ((ZMod.val_eq_zero g.val).mp h))
  refine sum_bij (fun g _ => g.val.val-1) ?_ ?_ ?_ ?_
  · intro g _
    rw [mem_range]
    have := g.val.val_lt
    have := hv g
    omega
  · intro g _ h _ e
    exact Units.ext (ZMod.val_injective _ (by have := hv g; have := hv h; omega))
  · intro i hi
    rw [mem_range] at hi
    have h := ZMod.val_natCast_of_lt (show i+1 < p by omega)
    have e : (↑(i+1 : ℕ) : ZMod p) ≠ 0 := by intro hz;rw [hz,ZMod.val_zero] at h;omega
    exact ⟨Units.mk0 _ e,mem_univ _,by change (↑(i+1 : ℕ) : ZMod p).val - 1 = i; rw [h]; omega⟩
  · intro g _
    rw [Nat.sub_add_cancel (hv g)]

theorem orbit_count {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    Nat.card (Orbits p) = tally p (p-1) := by
  classical
  let : Fintype (Model p) := Fintype.ofFinite _
  let : Fintype (Orbits p) := Fintype.ofFinite _
  let : ∀ g : (ZMod p)ˣ, Fintype (fixedBy (Model p) g) := fun _ => Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group (ZMod p)ˣ (Model p)
  rw [Fintype.card_units,ZMod.card] at h
  rw [Nat.card_eq_fintype_card,tally_units]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by omega)
  rw [← h,Finset.sum_mul]
  apply sum_congr rfl
  intro g _
  rw [← Nat.card_eq_fintype_card]; exact fixed_size hp g

set_option maxRecDepth 8192 in
theorem interval_primes : Raw.interval.length = 83 ∧
    ∀ p ∈ Raw.interval, p.Prime ∧ 41 ≤ p ∧ p < 500 := by
  rw [Raw.interval_list]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem totals :
    (Raw.interval.map (fun p => p*(p-1))).sum = 7008920 ∧
    (Raw.interval.map (fun p => tally p (p-1))).sum = 42916 ∧
    (Raw.interval.map (fun p => 2*p+10)).sum = 43508 := by
  rw [Raw.interval_list]
  decide +kernel

end CubicLifts
