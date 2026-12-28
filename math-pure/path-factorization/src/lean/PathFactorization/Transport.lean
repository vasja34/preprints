module

public import PathFactorization.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite mixed-information table. Row and column cuts specify the conditional
entropies, including jumps at zero. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open Finset Information
open scoped Classical

abbrev Chain (A : Type) := ℝ → Setoid A

structure Table where
  cells : Finset (ℝ × ℝ)
  mass : ℝ × ℝ → ℝ
  pos : ∀ c ∈ cells, 0 ≤ mass c

namespace Table
variable (T : Table)

def energy := ∑ c ∈ T.cells, T.mass c * (c.1 - c.2)^2

def levels := (T.cells.image Prod.fst) ∪ (T.cells.image Prod.snd)

def loss (a b : ℝ) :=
  ∑ c ∈ T.cells,
    ((if c.2 < b ∧ a ≤ c.1 then T.mass c else 0) +
      (if c.1 < b ∧ a ≤ c.2 then T.mass c else 0))

def Represents {A : Type} [Fintype A] (P Q : Chain A) : Prop :=
  ∀ a b, T.loss a b = given (P a) (Q b) + given (Q a) (P b)

theorem energy_nonneg : 0 ≤ T.energy :=
  sum_nonneg fun c hc => mul_nonneg (T.pos c hc) (sq_nonneg _)

theorem area_energy {s : Finset ℝ} (G : Grid s) (hs : T.levels ⊆ s) :
    G.area T.loss = T.energy := by
  unfold Grid.area loss energy
  simp only [mul_sum]
  rw [show (∑ t ∈ G.nodes, ∑ u ∈ G.nodes, ∑ c ∈ T.cells, G.width t * G.width u *
      ((if c.2 < min t u ∧ max t u ≤ c.1 then T.mass c else 0) +
       (if c.1 < min t u ∧ max t u ≤ c.2 then T.mass c else 0))) =
    ∑ c ∈ T.cells, ∑ t ∈ G.nodes, ∑ u ∈ G.nodes, G.width t * G.width u *
      ((if c.2 < min t u ∧ max t u ≤ c.1 then T.mass c else 0) +
       (if c.1 < min t u ∧ max t u ≤ c.2 then T.mass c else 0)) from by
      rw [sum_comm (s := T.cells)]
      exact sum_congr rfl fun _ _ => sum_comm]
  refine sum_congr rfl fun c hc => ?_
  have h₁ : c.1 ∈ s := hs (mem_union_left _ (mem_image_of_mem Prod.fst hc))
  have h₂ : c.2 ∈ s := hs (mem_union_right _ (mem_image_of_mem Prod.snd hc))
  simp only [mul_add, sum_add_distrib]
  have e := G.cell_area h₁ h₂ (T.mass c)
  have f := G.cell_area h₂ h₁ (T.mass c)
  unfold Grid.cross at e f
  rw [e,f]
  rcases le_total c.1 c.2 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

variable {X W : Type}

@[instance_reducible] def lifted (Q : Chain X) (W : Type) : Chain (X × W) := fun t =>
  Setoid.comap Prod.fst (Q t) ⊓ (if t ≤ 0 then Setoid.ker Prod.snd else ⊤)

@[instance_reducible] def sectionChain (P : Chain (X × W)) (w : W) : Chain X := fun t => slice (P t) w

@[instance_reducible] def swapped (P : Chain (X × W)) : Chain ((X × W) × W) := fun t =>
  Setoid.comap (fun x => (x.1.1,x.2)) (P t) ⊓
    (if t ≤ 0 then Setoid.ker (fun x => x.1.2) else ⊤)

theorem original_slice (P : Chain X) (w : W) (t : ℝ) :
    slice (lifted P W t) w = P t := by
  ext x y
  by_cases h : t ≤ 0
  · rw [lifted, ite_eq_left h]
    change (P t x y ∧ w = w) ↔ _
    simp
  · rw [lifted, ite_eq_right h, inf_top_eq]
    rfl

theorem swapped_slice (P : Chain (X × W)) (w : W) (t : ℝ) :
    slice (swapped P t) w = lifted (sectionChain P w) W t := by
  by_cases h : t ≤ 0
  · rw [swapped, lifted, ite_eq_left h, ite_eq_left h]
    rfl
  · rw [swapped, lifted, ite_eq_right h, ite_eq_right h]
    rfl

/-- The section is chosen for the entire path, even if it has negative transitions. -/
theorem section_energy [Fintype X] [Fintype W] [Nonempty W]
    (P : Chain (X × W)) (S : W → Table)
    (hT : T.Represents (lifted P W) (swapped P))
    (hS : ∀ w, (S w).Represents P (lifted (sectionChain P w) W)) :
    ∑ w, (S w).energy ≤ ∑ _w : W, T.energy := by
  let s := T.levels ∪ univ.biUnion fun w => (S w).levels
  obtain ⟨G⟩ := Grid.exists_grid s
  have ha (w : W) : (S w).energy = G.area (S w).loss :=
    ((S w).area_energy G (fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨w,mem_univ _,h⟩))).symm
  have hb (_w : W) : T.energy = G.area T.loss :=
    (T.area_energy G subset_union_left).symm
  simp_rw [ha, hb (Classical.arbitrary W)]
  rw [← G.area_sum (fun w => (S w).loss), ← G.area_sum (fun _ : W => T.loss)]
  apply G.area_mono
  intro a b
  have h₁ := mean_slice (lifted P W a) (swapped P b)
  have h₂ := mean_slice (swapped P a) (lifted P W b)
  simp only [original_slice, swapped_slice] at h₁ h₂
  simp only [fun w => hS w a b, hT a b, sum_add_distrib]
  exact add_le_add h₁ h₂

theorem one_section [Fintype X] [Fintype W] [Nonempty W]
    (P : Chain (X × W)) (S : W → Table)
    (hT : T.Represents (lifted P W) (swapped P))
    (hS : ∀ w, (S w).Represents P (lifted (sectionChain P w) W)) :
    ∃ w, (S w).energy ≤ T.energy := by
  obtain ⟨w,_,h⟩ := exists_le_of_sum_le univ_nonempty (T.section_energy P S hT hS)
  exact ⟨w,h⟩

end Table
end PathFactorization
