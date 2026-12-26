module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Abel

@[expose] public section
namespace SmithLayers
open Finset

theorem first_layer {a b c d : ℕ} (lower : a ≤ c) (upper : b ≤ d)
    (total : a+b=c+d) : a=c ∧ b=d := by omega

/-- The specialized relation is taken inside the two integral coordinate boxes. -/
theorem divide_image {V G : Type*} [AddCommGroup G] (p : ℕ)
    (t : V → G) (D : Set V) (X : AddSubgroup G)
    (im : ∀ z, z ∈ X ↔ ∃ v ∈ D, t v = z)
    (K : Set (V × G)) (sp : ∀ v y, (v,y) ∈ K ↔ v ∈ D ∧ t v + p • y = 0) (y : G) :
    (∃ v, (v,y) ∈ K) ↔ p • y ∈ X := by
  rw [← X.neg_mem_iff,im]
  simp only [sp,eq_neg_iff_add_eq_zero]

/-- Finite lengths on intervals bounded below by some floor. Values elsewhere
    are irrelevant. The diamond and simultaneous shift are local input laws. -/
structure Meter (P : Type*) [Lattice P] [OrderTop P] where
  floorAt : ℕ → P
  start : floorAt 0 = ⊤
  down : Antitone floorAt
  shrink : P → P
  lift : P → P
  mono : Monotone lift
  part : ∀ X, shrink (lift X) = X ⊓ floorAt 1
  size : P → P → ℕ
  refl : ∀ N, size (floorAt N) (floorAt N) = 0
  chain : ∀ {X Y Z N}, floorAt N ≤ Z → Z ≤ Y → Y ≤ X →
    size X Z = size X Y + size Y Z
  modular : ∀ X Y N, floorAt N ≤ Y →
    size (X ⊔ Y) (X ⊔ floorAt N) =
      size Y ((X ⊓ Y) ⊔ floorAt N)
  shift : ∀ X N, size (shrink X ⊔ floorAt (N+1)) (floorAt (N+1)) =
    size (X ⊔ floorAt N) (floorAt N)
  rank : P → ℕ
  reads : ∀ X, rank X = size (X ⊔ floorAt 1) (floorAt 1)
  ordered : Monotone rank

namespace Meter
variable {P : Type*} [Lattice P] [OrderTop P] (m : Meter P)
def cut (X : P) (n : ℕ) := m.size (X ⊔ m.floorAt n) (m.floorAt n)
def readAt (X : P) (n : ℕ) := m.rank (m.lift^[n] X)
def gap (X Y : P) (n : ℕ) := m.readAt (X ⊔ Y) n - m.readAt Y n
def thick (X Y : P) (N : ℕ) :=
  m.size ((X ⊔ Y) ⊔ m.floorAt N) (Y ⊔ m.floorAt N)

theorem next_cut (X : P) (n : ℕ) :
    m.cut X (n+1) = m.rank X + m.cut (m.lift X) n := by
  have h := m.down (show 1 ≤ n+1 by omega)
  have a := m.chain (N:=n+1) le_rfl h (le_sup_right (a:=X))
  have b := m.chain (N:=n+1) le_rfl (le_sup_right (a:=X)) (sup_le_sup_left h X)
  have c := m.chain (N:=n+1) le_rfl (le_sup_right (a:=X ⊓ m.floorAt 1))
    (sup_le inf_le_right h)
  rw [m.modular X _ _ h] at b
  rw [m.reads]
  unfold cut
  rw [← m.shift (m.lift X) n, m.part]
  omega

theorem sum_cut (X : P) (N : ℕ) :
    m.cut X N = ∑ i ∈ range N, m.readAt X i := by
  induction N generalizing X with
  | zero =>
    have h : X ⊔ m.floorAt 0 = m.floorAt 0 := by simp [m.start]
    rw [cut,h,m.refl,sum_range_zero]
  | succ n ih =>
    rw [m.next_cut, ih, sum_range_succ',add_comm]
    simp [readAt,Function.iterate_succ_apply]

theorem prefix_exact (X Y : P) (N : ℕ) :
    m.thick X Y N = ∑ i ∈ range N, m.gap X Y i := by
  have a : m.cut (X ⊔ Y) N = m.thick X Y N + m.cut Y N :=
    m.chain (N:=N) le_rfl le_sup_right (sup_le_sup_right le_sup_right _)
  rw [m.sum_cut,m.sum_cut] at a
  apply Nat.add_right_cancel (m:=∑ i ∈ range N, m.readAt Y i)
  rw [← a,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (Nat.sub_add_cancel (m.ordered (m.mono.iterate i le_sup_right))).symm

theorem directed (rel : P → P → ℕ∞)
    (continuous : ∀ X Y, rel X Y = ⨆ N, (m.thick X Y N : ℕ∞)) (X Y : P) :
    rel X Y = ⨆ N, ((∑ i ∈ range N, m.gap X Y i : ℕ) : ℕ∞) := by
  simp_rw [continuous,m.prefix_exact]

end Meter
end SmithLayers
