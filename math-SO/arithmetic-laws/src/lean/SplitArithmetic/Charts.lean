import SplitArithmetic.Trades

/-! A chart is checked against the relation lattice. Its definition does
not mention the answer about actions or products. -/
namespace SplitArithmetic
open Matrix

abbrev Plane := ℤ × ℤ
def up : Plane := (0, 1)
def right : Plane := (1, 0)
def west : Plane := (-1, 0)

variable {ι : Type} [Fintype ι]
abbrev Label (ι : Type) := Col ι →ₗ[ℤ] Plane

structure Chart (P : ArrayZ ι) (q : Label ι) : Prop where
  onto : Function.Surjective q
  exactness : ∀ x, q x = 0 ↔ ∃ z, x = boundary P z

def mark (P : ArrayZ ι) (q : Label ι) (a : Plane) :=
  ∃ z, P *ᵥ z = z ∧ q z = a

def level (m : ℤ) (a : Plane) := m ∣ a.2

structure Frame (P : ArrayZ ι) (q : Label ι) (m : ℤ) : Prop extends Chart P q where
  sign : 0 ≤ m
  stationary : ∀ a, mark P q a ↔ level m a

variable {P : ArrayZ ι} {q : Label ι} {m : ℤ}

theorem Chart.respects (c : Chart P q) (z : Col ι) : q (P *ᵥ z) = q z := by
  have h := (c.exactness (boundary P z)).mpr ⟨z, rfl⟩
  rw [boundary, map_sub, sub_eq_zero] at h
  exact h.symm

theorem extend_vector (x : Col ι) (h : Col ι) (pos : ∀ i, 0 < h i) :
    ∃ k : ℤ, ∀ i, 0 < (x + k • h) i := by
  let k := (∑ i, |x i|) + 1
  have g : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hk : 0 < k := by unfold k; omega
  refine ⟨k, fun i => ?_⟩
  have a : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  have b : k ≤ k * h i := le_mul_of_one_le_right hk.le (pos i)
  have d := neg_le_abs (x i)
  change 0 < x i + k * h i
  unfold k at *
  omega

theorem neutral_column (c : Chart P q) {h} (e : P *ᵥ h = h + h) : q h = 0 := by
  have v := c.respects h
  rw [e, map_add] at v
  exact add_left_cancel (v.trans (add_zero _).symm)

variable [DecidableEq ι]

def trays (P : ArrayZ ι) (z : Col ι) :=
  ∃ x y, Bag x ∧ Bag y ∧ Trade P (z+y) x ∧ P *ᵥ x + y = x + P *ᵥ y

theorem Chart.trades (c : Chart P q) (s : Sheet P) {x y} (u : Bag x) (v : Bag y) :
    Trade P x y ↔ q x = q y := by
  rw [comparison s u v, ← c.exactness, map_sub, sub_eq_zero]

theorem Chart.represent [Nonempty ι] (c : Chart P q) (s : Sheet P) (a : Plane) :
    ∃ z, Bag z ∧ q z = a := by
  obtain ⟨x, rfl⟩ := c.onto a
  obtain ⟨h, hp, he⟩ := positive_column s
  obtain ⟨k, e⟩ := extend_vector x h hp
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨x+k • h, ⟨fun j => (e j).le, fun f => (e i).ne' (congrFun f i)⟩,
    by rw [map_add, map_zsmul, neutral_column c he, smul_zero, add_zero]⟩

theorem tray_test (s : Sheet P) (c : Chart P q) (z : Col ι) (hz : Bag z) :
    trays P z ↔ mark P q (q z) := by
  constructor
  · rintro ⟨x, y, hx, hy, eq, same⟩
    rw [c.trades s (bag_more hz hy.1) hx, map_add] at eq
    refine ⟨x-y, ?_, ?_⟩
    · rw [mulVec_sub, sub_eq_sub_iff_add_eq_add]
      exact same
    rw [map_sub, ← eq, add_sub_cancel_right]
  rintro ⟨v, hv, g⟩
  obtain ⟨i, _⟩ := locate hz
  let : Nonempty ι := ⟨i⟩
  obtain ⟨x, y, hx, hy, rfl⟩ := parts v
  rw [map_sub, sub_eq_iff_eq_add] at g
  rw [mulVec_sub, sub_eq_sub_iff_add_eq_add] at hv
  exact ⟨x, y, hx, hy, (c.trades s (bag_more hz hy.1) hx).mpr (by rw [map_add, ← g]), hv⟩

end SplitArithmetic
