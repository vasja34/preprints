module

public import FlagResolution.Lift
public import FlagResolution.IntegralTable
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A finite set of normalized tables at bounded dimension -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set MeasureTheory

theorem query_finite {t : Set ℝ} (h : t.Finite) : {i : Query | i.onSet t}.Finite := by
  have p := h.prod h
  have u := ((h.image Query.A).union (h.image Query.B)).union (h.image Query.C)
  have m := ((p.image (Function.uncurry Query.AB)).union
    (p.image (Function.uncurry Query.CA))).union (p.image (Function.uncurry Query.CB))
  have tr := (h.prod p).image fun j => Query.T j.1 j.2.1 j.2.2
  apply ((u.union m).union tr).subset
  intro i e
  cases i with
  | A a => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a,e,rfl⟩)))
  | B a => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a,e,rfl⟩)))
  | C a => exact Or.inl (Or.inl (Or.inr ⟨a,e,rfl⟩))
  | AB a b => exact Or.inl (Or.inr (Or.inl (Or.inl ⟨(a,b),e,rfl⟩)))
  | CA a b => exact Or.inl (Or.inr (Or.inl (Or.inr ⟨(a,b),e,rfl⟩)))
  | CB a b => exact Or.inl (Or.inr (Or.inr ⟨(a,b),e,rfl⟩))
  | T a b c => exact Or.inr ⟨(a,b,c),e,rfl⟩

abbrev ListOf (S : Finset ℝ) := {i : Query // i.onSet (cuts S)}

instance queries (S : Finset ℝ) : Fintype (ListOf S) :=
  (query_finite (cuts_finite S)).fintype

def column (S : Finset ℝ) (a : ListOf S → ℝ) :=
  ∃ x : Vec S, Listed x ∧ ∀ i : ListOf S, clipped (fraction x) i = a i

def records (K : Type) [Field K] (S : Finset ℝ) : Set (ListOf S → ℝ) :=
  {a | column S a ∧ ∃ w : Draw, w.scalars = ⟨K,inferInstance⟩ ∧ w.dim ≤ 2*3^S.card ∧ ∀ i : ListOf S, w.read i = a i}

theorem available (K : Type) [Field K] {S : Finset ℝ} (pos : ∀ a ∈ S, (0:ℝ) < a)
    {a : ListOf S → ℝ} : a ∈ records K S ↔ column S a := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨x,c,e⟩ := h
  obtain ⟨w,b,d,z⟩ := lift pos K c
  exact ⟨w,b,d,fun i => (z _ i.property).trans (e i)⟩

theorem record_finite (K : Type) [Field K] (S : Finset ℝ) : (records K S).Finite := by
  let D := 2*3^S.card
  let q (p : Fin (D+1) × Fin (D+1)) := (p.1.val:ℝ)/p.2.val
  apply (Set.Finite.pi' (fun _ : ListOf S => finite_range q)).subset
  rintro _ ⟨_,w,_,d,e⟩ i
  rw [← e i]
  have a : w.count i ≤ (D:ℤ) := (w.count_bounds i).2.trans (by exact_mod_cast d)
  change w.dim ≤ D at d
  have b := (w.count_bounds i).1
  refine ⟨(⟨(w.count i).toNat,by omega⟩,⟨w.dim,by omega⟩),?_⟩
  change ((w.count i).toNat:ℝ)/w.dim = _
  rw [Draw.read,← Int.cast_natCast,Int.toNat_of_nonneg b]

end FlagResolution.Cells
