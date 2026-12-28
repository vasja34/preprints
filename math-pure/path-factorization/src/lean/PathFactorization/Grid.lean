module

public import PathFactorization.Conditional
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Layer sums over arbitrary signed scores. There are no measurability conventions
hidden in the two-dimensional area calculation. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open Finset
open scoped Classical

structure Grid (s : Finset ℝ) where
  base : ℝ
  nodes : Finset ℝ
  width : ℝ → ℝ
  inside : nodes ⊆ s
  size : nodes.card ≤ s.card - 1
  pos : ∀ t ∈ nodes, 0 < width t
  levels : ∀ a ∈ s, a = base + ∑ t ∈ nodes, if t ≤ a then width t else 0

namespace Grid

theorem exists_grid (s : Finset ℝ) : Nonempty (Grid s) := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨⟨0, ∅, fun _ => 0, by simp, by simp, by simp, by simp⟩⟩
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨G⟩ := ih
      have hm := s.max'_mem hs
      have htop := ha _ hm
      have hn : a ∉ s := fun h => lt_irrefl _ (ha _ h)
      have hnm : a ∉ G.nodes := fun h => hn (G.inside h)
      refine ⟨⟨G.base, insert a G.nodes,
        fun t => if t = a then a - s.max' hs else G.width t, ?_, ?_, ?_, ?_⟩⟩
      · exact insert_subset_insert a G.inside
      · rw [card_insert_of_notMem hnm,card_insert_of_notMem hn]
        have hp := card_pos.mpr hs
        have hk := G.size
        omega
      · intro t ht
        rcases mem_insert.mp ht with h|h
        · subst t
          simpa using sub_pos.mpr htop
        · rw [ite_eq_right (ha t (G.inside h)).ne]
          exact G.pos t h
      · intro b hb
        have hsimp : (∑ t ∈ G.nodes, if t ≤ b then
            (if t = a then a-s.max' hs else G.width t) else (0:ℝ)) =
            ∑ t ∈ G.nodes, if t ≤ b then G.width t else 0 := by
          refine sum_congr rfl fun t ht => ?_
          rw [ite_eq_right (ha t (G.inside ht)).ne]
        rw [sum_insert hnm, hsimp, ite_eq_left rfl]
        rcases mem_insert.mp hb with h|h
        · subst b
          rw [ite_eq_left le_rfl]
          have he : (∑ t ∈ G.nodes, if t ≤ a then G.width t else 0) =
              ∑ t ∈ G.nodes, if t ≤ s.max' hs then G.width t else 0 := by
            refine sum_congr rfl fun t ht => ?_
            rw [ite_eq_left (ha t (G.inside ht)).le, ite_eq_left (le_max' _ _ (G.inside ht))]
          rw [he]
          linarith [G.levels _ hm]
        · rw [ite_eq_right (not_le.mpr (ha b h)),zero_add]
          exact G.levels b h
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨⟨a, ∅, fun _ => 0, by simp, by simp, by simp, by simp⟩⟩

variable {s : Finset ℝ} (G : Grid s)

def increment (a b t : ℝ) := if b < t ∧ t ≤ a then G.width t else 0

theorem interval {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hle : b ≤ a) :
    ∑ t ∈ G.nodes, G.increment a b t = a - b := by
  have he : (∑ t ∈ G.nodes, G.increment a b t) =
      (∑ t ∈ G.nodes, if t ≤ a then G.width t else 0) -
      ∑ t ∈ G.nodes, if t ≤ b then G.width t else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [increment]
    rcases le_or_gt t b with h|h
    · simp [h, h.trans hle, not_lt.mpr h]
    · simp [h,not_le.mpr h]
  rw [he]
  linarith [G.levels _ ha, G.levels _ hb]

theorem positive_part {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ∑ t ∈ G.nodes, G.increment a b t = max (a-b) 0 := by
  rcases le_total b a with h|h
  · rw [G.interval ha hb h,max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    refine sum_eq_zero fun t _ => ite_eq_right ?_
    exact fun ht => (not_lt.mpr (ht.2.trans h)) ht.1

def cross (a b t u : ℝ) : Prop := b < min t u ∧ max t u ≤ a

instance decCross (a b t u : ℝ) : Decidable (cross a b t u) := by
  unfold cross
  infer_instance

theorem cell_area {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h : ℝ) :
    (∑ t ∈ G.nodes, ∑ u ∈ G.nodes, G.width t * G.width u *
      (if cross a b t u then h else 0)) = h * (max (a-b) 0)^2 := by
  rw [← G.positive_part ha hb, sq, sum_mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  have eq : cross a b t u ↔ (b < t ∧ t ≤ a) ∧ (b < u ∧ u ≤ a) := by
    simp only [cross, lt_min_iff, max_le_iff]
    tauto
  simp only [eq, increment]
  by_cases h₁ : b < t ∧ t ≤ a <;> by_cases h₂ : b < u ∧ u ≤ a <;> simp [h₁,h₂]
  ring

def area (f : ℝ → ℝ → ℝ) :=
  ∑ t ∈ G.nodes, ∑ u ∈ G.nodes, G.width t * G.width u * f (max t u) (min t u)

theorem area_add (f g : ℝ → ℝ → ℝ) :
    G.area (fun a b => f a b + g a b) = G.area f + G.area g := by
  simp only [area, mul_add, sum_add_distrib]

theorem area_sum {W : Type} [Fintype W] (f : W → ℝ → ℝ → ℝ) :
    G.area (fun a b => ∑ w, f w a b) = ∑ w, G.area (f w) := by
  simp only [area, mul_sum]
  rw [sum_comm (s := (univ : Finset W))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem area_mono {f g : ℝ → ℝ → ℝ} (h : ∀ a b, f a b ≤ g a b) : G.area f ≤ G.area g := by
  exact sum_le_sum fun t ht => sum_le_sum fun u hu =>
    mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg (G.pos t ht).le (G.pos u hu).le)


end Grid
end PathFactorization
