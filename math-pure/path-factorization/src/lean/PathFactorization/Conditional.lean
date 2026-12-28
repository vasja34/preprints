module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conditioning a pair of arbitrary finite partitions on one further finite coordinate.
The arguments use counts rather than a choice of names for partition cells. -/
@[expose] public section
noncomputable section
namespace PathFactorization
namespace Information

open Finset
open scoped Classical

variable {A W : Type} [Fintype A] [Fintype W]

def fibre (P : Setoid A) (x : A) : Finset A := univ.filter fun y => P x y

def count (P : Setoid A) (x : A) : ℝ := (fibre P x).card

@[simp] theorem in_fibre {P : Setoid A} {x y : A} : y ∈ fibre P x ↔ P x y := by
  simp [fibre]

theorem positive (P : Setoid A) (x : A) : 0 < count P x := by
  have h := card_pos.mpr (show (fibre P x).Nonempty from ⟨x,in_fibre.mpr (P.refl x)⟩)
  unfold count
  exact_mod_cast h

theorem same_fibre {P : Setoid A} {x y : A} (h : P x y) : fibre P x = fibre P y := by
  ext i
  rw [in_fibre, in_fibre]
  exact ⟨fun hi => P.trans (P.symm h) hi, P.trans h⟩

theorem same_count {P : Setoid A} {x y : A} (h : P x y) : count P x = count P y := by
  rw [count, count, same_fibre h]

/-- A direct count of the pairs in each equivalence class. -/
theorem class_sum (P : Setoid A) (f : A → ℝ) :
    ∑ x, count P x * f x = ∑ y, ∑ x ∈ fibre P y, f x := by
  calc
    _ = ∑ x, ∑ y, if P x y then f x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp [count, fibre]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      simp only [fibre, sum_filter]
      apply sum_congr rfl
      intro x _
      exact if_congr ⟨P.symm, P.symm⟩ rfl rfl

theorem overlap_bound (P R : Setoid A) (y z : A) :
    ∑ x ∈ fibre P y, (if R x z then (count (P ⊓ R) x)⁻¹ else 0) ≤ 1 := by
  rw [← sum_filter]
  let S := (fibre P y).filter fun x => R x z
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu⟩ := hs
    obtain ⟨huy,huz⟩ := mem_filter.mp hu
    have hS : S = fibre (P ⊓ R) u := by
      ext x
      simp only [S, mem_filter, in_fibre]
      have yy := in_fibre.mp huy
      change P y x ∧ R x z ↔ P u x ∧ R u x
      exact ⟨fun h => ⟨P.trans (P.symm yy) h.1, R.trans huz (R.symm h.2)⟩,
        fun h => ⟨P.trans yy h.1, R.trans (R.symm h.2) huz⟩⟩
    change ∑ x ∈ S, (count (P ⊓ R) x)⁻¹ ≤ 1
    rw [hS]
    calc
      _ = ∑ _x ∈ fibre (P ⊓ R) u, (count (P ⊓ R) u)⁻¹ := by
        exact sum_congr rfl fun x hx => by rw [same_count (in_fibre.mp hx)]
      _ ≤ 1 := le_of_eq (by
        rw [sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (positive _ _).ne')
  · change ∑ x ∈ S, (count (P ⊓ R) x)⁻¹ ≤ 1
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp
/-- A fibre-wise log-sum estimate. Refinement is ordered by inclusion of relations. -/
theorem ratio_bound (P B R : Setoid A) (hp : P ≤ B) :
    ∑ x, count P x * (count (B ⊓ R) x / count (P ⊓ R) x / count B x) ≤
      ∑ _x : A, (1 : ℝ) := by
  rw [class_sum]
  refine sum_le_sum fun y _ => ?_
  have hb := positive B y
  calc
    _ = (∑ z ∈ fibre B y, ∑ x ∈ fibre P y,
        if R x z then (count (P ⊓ R) x)⁻¹ else 0) / count B y := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun x hx => ?_
      have he : B y x := hp (in_fibre.mp hx)
      rw [← sum_filter]
      have hi : (fibre B y).filter (fun z => R x z) = fibre (B ⊓ R) x := by
        rw [same_fibre he]
        ext u
        simp only [mem_filter, in_fibre]
        rfl
      rw [hi, sum_const, nsmul_eq_mul, same_count he, div_eq_mul_inv (count _ x)]
      rfl
    _ ≤ 1 := by
      rw [div_le_iff₀ hb, one_mul]
      simpa [count] using (sum_le_sum (s := fibre B y) fun z _ => overlap_bound P R y z)

def cost (P B : Setoid A) (x : A) : ℝ :=
  Real.log (count B x) - Real.log (count (P ⊓ B) x)

/-- The unnormalized version avoids an implicit field hypothesis on the alphabet size. -/
theorem condition_sum (P B R : Setoid A) :
    ∑ x, cost P (B ⊓ R) x ≤ ∑ x, cost P B x := by
  let J := P ⊓ B
  have h := ratio_bound J B R inf_le_right
  have estimate (x : A) : cost P (B ⊓ R) x - cost P B x ≤
      count J x * (count (B ⊓ R) x / count (J ⊓ R) x / count B x) - 1 := by
    have h₁ := positive J x
    have h₂ := positive (B ⊓ R) x
    have h₃ := positive (J ⊓ R) x
    have h₄ := positive B x
    have he := Real.log_le_sub_one_of_pos (show
      0 < count J x * (count (B ⊓ R) x / count (J ⊓ R) x / count B x) by positivity)
    rw [Real.log_mul h₁.ne' (by positivity), Real.log_div (by positivity) h₄.ne',
      Real.log_div h₂.ne' h₃.ne'] at he
    unfold cost
    rw [← inf_assoc]
    dsimp [J] at he
    linarith
  have hm := sum_le_sum (s := univ) fun x _ => estimate x
  simp only [sum_sub_distrib] at hm
  linarith

def slice (P : Setoid (A × W)) (w : W) : Setoid A :=
  Setoid.comap (fun a => (a,w)) P

def given (P B : Setoid A) : ℝ :=
  (∑ x, cost P B x) / Fintype.card A

theorem count_slice (P : Setoid (A × W)) (x : A) (w : W) :
    count (P ⊓ Setoid.ker Prod.snd) (x,w) = count (slice P w) x := by
  have eq : fibre (P ⊓ Setoid.ker Prod.snd) (x,w) = (fibre (slice P w) x) ×ˢ {w} := by
    ext ⟨u,v⟩
    simp only [in_fibre, mem_product, mem_singleton]
    change (P (x,w) (u,v) ∧ w=v) ↔ (P (x,w) (u,w) ∧ v=w)
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨h,rfl⟩
  simp [count, eq]

theorem mean_slice [Nonempty W] (P B : Setoid (A × W)) :
    ∑ w, given (slice P w) (slice B w) ≤ ∑ _w : W, given P B := by
  have h := condition_sum P B (Setoid.ker Prod.snd)
  have he (x : A) (w : W) :
      cost P (B ⊓ Setoid.ker Prod.snd) (x,w) = cost (slice P w) (slice B w) x := by
    rw [cost, cost, ← inf_assoc, count_slice, count_slice]
    rfl
  rw [Fintype.sum_prod_type] at h
  simp_rw [he] at h
  rw [sum_comm] at h
  rw [sum_const, nsmul_eq_mul, card_univ]
  unfold given
  rw [← Finset.sum_div, Fintype.card_prod]
  push_cast
  have hw : (Fintype.card W : ℝ) ≠ 0 := by positivity
  rw [← div_div, mul_div_cancel₀ _ hw]
  exact div_le_div_of_nonneg_right h (by positivity)

end Information
end PathFactorization
