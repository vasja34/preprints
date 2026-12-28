module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cost inversion, optimal probe depth, and slope separation

Formalizes the exact arithmetic and scheduling laws behind "shorter is not faster":
* Exact cost-inversion equivalence `b * v > a * u ↔ v / u > a / b` (`price_of_shortening`)
* Rate factorization `hits / starts = (hits / blocks) * (blocks / starts)` (`per_block`)
* Smith-type two-stage ratio ordering rules (`cost_swap`, `ratio_rule`, `horizon`, `merge_order`, `first_mass_swap`)
* Quadratic probe-depth peak `t / (a + b * t)^2 ≤ 1 / (4 * a * b)` attained uniquely at `a = b * t`
* Lattice slope separation under `|a * d - b * c| ≥ 1` (`separated`)
* Monotonicity of exclusions, modular support preservation, and fallback soundness
-/

@[expose] public section

namespace ShorterNotFaster

theorem price_of_shortening {a b u v : ℝ} (hb : 0 < b) (hu : 0 < u) :
    b * v < a * u ↔ v / u < a / b := by
  rw [div_lt_div_iff₀ hu hb, mul_comm v b]

theorem shorter_is_slower {a b u v : ℝ} (hb : 0 < b) (hu : 0 < u) :
    a * u < b * v ↔ a / b < v / u := by
  rw [div_lt_div_iff₀ hb hu, mul_comm a u, mul_comm v b]

theorem per_block (hits starts blocks : ℝ) (ha : 0 < starts) (hb : 0 < blocks) :
    hits / starts = hits / blocks * (blocks / starts) := by
  field_simp

theorem cost_swap (m x y cx cy : ℝ) :
    cx * m + cy * (m - x) ≤ cy * m + cx * (m - y) ↔ cx * y ≤ cy * x := by
  constructor <;> intro h <;> linarith

theorem ratio_rule (x y cx cy : ℝ) (hx : 0 < cx) (hy : 0 < cy) :
    y / cy ≤ x / cx ↔ cx * y ≤ cy * x := by
  rw [div_le_div_iff₀ hy hx, mul_comm y, mul_comm x]

theorem horizon_ratio {x y c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    y / d ≤ x / c ↔ c + (1 - x) * d ≤ d + (1 - y) * c := by
  rw [div_le_div_iff₀ hd hc]
  constructor <;> intro h <;> linarith

theorem merge_order (p q c d : ℝ) :
    c + (1 - p) * d ≤ d + (1 - q) * c ↔ q * c ≤ p * d := by
  constructor <;> intro h <;> linarith

theorem first_mass_swap (a b w v t : ℤ) :
    w * (t + a) + v * (t + a + b) - (v * (t + b) + w * (t + b + a)) = v * a - w * b := by
  ring

theorem owner_bound (owner first : ℕ) (h : first ≤ owner) (k : ℕ)
    (inside : owner ≤ k) : first ≤ k :=
  le_trans h inside

theorem depth_model (a b h : ℝ) :
    (a + b * h) ^ 2 - 4 * a * b * h = (a - b * h) ^ 2 := by
  ring

theorem optimal_depth (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    t / (a + b * t) ^ 2 ≤ 1 / (4 * a * b) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a - b * t)]

theorem at_balance (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    t / (a + b * t) ^ 2 = 1 / (4 * a * b) ↔ a = b * t := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have p : (a - b * t) ^ 2 = 0 := by linarith [depth_model a b t]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp p)
  · intro h
    rw [h]
    ring

theorem square_id (a b p q : ℝ) :
    (a * p + b * q) ^ 2 - 4 * (a * b) * (p * q) = (a * p - b * q) ^ 2 := by
  ring

theorem neighbor_id (a b c d p q : ℝ) :
    d * (a * p - b * q) - b * (c * p - d * q) = (a * d - b * c) * p := by
  ring

theorem separated (a b c d p q u v : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hp : 0 < p) (det : 1 ≤ |a * d - b * c|) (small : d * u + b * v < p)
    (one : |a * p - b * q| ≤ u) : ¬ |c * p - d * q| ≤ v := by
  intro two
  have h : p ≤ |(a * d - b * c) * p| := by
    rw [abs_mul, abs_of_pos hp]
    simpa using mul_le_mul_of_nonneg_right det hp.le
  rw [← neighbor_id a b c d p q] at h
  have z := h.trans (abs_sub _ _)
  rw [abs_mul, abs_mul b, abs_of_nonneg hd, abs_of_nonneg hb] at z
  exact not_lt_of_ge (z.trans (add_le_add
    (mul_le_mul_of_nonneg_left one hd) (mul_le_mul_of_nonneg_left two hb))) small

theorem exclusion_decrease {α : Type} [DecidableEq α]
    (action old more : Finset α) (h : old ⊆ more) :
    (action \ more).card ≤ (action \ old).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_sdiff] at hi ⊢
  exact ⟨hi.1, fun ha => hi.2 (h ha)⟩

theorem fresh_exclusions {α : Type} [DecidableEq α] (shell old : Finset α) :
    (old ∪ shell).card = old.card + (shell \ old).card := by
  have he : old ∪ shell = old ∪ (shell \ old) := by ext; simp
  rw [he, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)

/-- Modular support of a supplementary product/sum filter; zero retains every residue. -/
def sumSupported (m product sum : ℕ) : Prop :=
  product % m = 0 ∨ ∃ u < m, ∃ v < m, (u * v) % m = product % m ∧ (u + v) % m = sum % m

theorem mask_keeps_witness (m x y : ℕ) (hm : 0 < m) :
    sumSupported m (x * y) (x + y) := by
  right
  exact ⟨x % m, Nat.mod_lt _ hm, y % m, Nat.mod_lt _ hm,
    (Nat.mul_mod x y m).symm, (Nat.add_mod x y m).symm⟩

theorem fallback_keeps (a b : List ℕ) (hit : ℕ → Prop) (h : ∃ k ∈ b, hit k) :
    ∃ k ∈ a ++ b, hit k := by
  obtain ⟨k, hk, hhit⟩ := h
  exact ⟨k, List.mem_append.mpr (.inr hk), hhit⟩

end ShorterNotFaster
