module

public import PathFactorization.Transport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Charging a pair of transitions to the gaps between distinct target scores. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open Finset
open scoped Classical

structure Nearest (S : Finset ℝ) where
  snap : ℝ → ℝ
  mem : ∀ a, snap a ∈ S
  best : ∀ a, ∀ b ∈ S, (a - snap a)^2 ≤ (a-b)^2

namespace Nearest

theorem exists_nearest {S : Finset ℝ} (hs : S.Nonempty) : Nonempty (Nearest S) := by
  choose r hm hb using fun a : ℝ => S.exists_min_image (fun b => (a-b)^2) hs
  exact ⟨r,hm,hb⟩

variable {S : Finset ℝ} (q : Nearest S)

theorem monotone : Monotone q.snap := by
  intro x y h
  rcases h.eq_or_lt with h | h
  · exact le_of_eq (congrArg _ h)
  by_contra! he
  have h₁ := q.best x _ (q.mem y)
  have h₂ := q.best y _ (q.mem x)
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr he)]

theorem cost (a : ℝ) {b : ℝ} (hb : b ∈ S) :
    (q.snap a - b)^2 ≤ 4 * (a-b)^2 := by
  nlinarith [q.best a b hb, sq_nonneg (2*a - q.snap a - b)]

end Nearest

def past (a b t : ℝ) : Prop := (b < t ∧ t ≤ a) ∨ (a < t ∧ t ≤ b)

instance decPast (a b t : ℝ) : Decidable (past a b t) := by unfold past; infer_instance

namespace Grid

variable {s : Finset ℝ} (G : Grid s)

theorem crossed {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    (∑ t ∈ G.nodes, if past a b t then G.width t ^ 2 else 0) ≤ (a-b)^2 := by
  have h : ∀ {x y : ℝ}, x ∈ s → y ∈ s → y ≤ x →
      (∑ t ∈ G.nodes, if past x y t then G.width t ^ 2 else 0) ≤ (x-y)^2 := by
    intro x y hx hy hyx
    rw [← G.interval hx hy hyx]
    refine le_trans ?_ (sum_sq_le_sq_sum_of_nonneg (s := G.nodes)
      (f := G.increment x y) (fun t ht => ?_))
    · apply sum_le_sum
      intro t _
      have he : ¬ (x<t ∧ t≤y) := fun ht => (not_lt.mpr (ht.2.trans hyx)) ht.1
      simp only [increment, past, he, or_false]
      split <;> simp
    · unfold increment
      split
      · exact (G.pos _ ht).le
      · exact le_rfl
  rcases le_total b a with h₁|h₁
  · exact h ha hb h₁
  · simpa only [past, or_comm, sub_sq_comm b a] using h hb ha h₁

end Grid

namespace Table

def variation (T : Table) (r : ℝ → ℝ) (t : ℝ) :=
  ∑ c ∈ T.cells, if past (r c.1) c.2 t then T.mass c else 0

variable {s : Finset ℝ} (T : Table) (q : Nearest s)

theorem rounding_cost (hs : ∀ c ∈ T.cells, c.2 ∈ s) :
    ∑ c ∈ T.cells, T.mass c * (c.1-q.snap c.1)^2 ≤ T.energy :=
  sum_le_sum fun _c hc => mul_le_mul_of_nonneg_left (q.best _ _ (hs _ hc)) (T.pos _ hc)

theorem crossing_cost (G : Grid s) (hs : ∀ c ∈ T.cells, c.2 ∈ s) :
    ∑ t ∈ G.nodes, G.width t ^ 2 * T.variation q.snap t ≤ 4 * T.energy := by
  unfold variation energy
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun c hc => ?_
  have hb := hs c hc
  calc
    _ = T.mass c * ∑ t ∈ G.nodes, if past (q.snap c.1) c.2 t then G.width t ^ 2 else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      split <;> ring
    _ ≤ T.mass c * (4 * (c.1-c.2)^2) :=
      mul_le_mul_of_nonneg_left ((G.crossed (q.mem c.1) hb).trans (q.cost _ hb)) (T.pos _ hc)
    _ = _ := by ring

end Table
end PathFactorization
