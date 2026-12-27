module

public import History.Flagged

@[expose] public section

/-! Weighted arrays of four rows over any finite-dimensional input space.
Both constructions use this same diagonal and the same row restrictions. -/
namespace History
noncomputable section
open Module

@[instance_reducible]
def listedRows : Fintype Row :=
  ⟨{.ref,.x,.y,.z}, by intro r; cases r <;> simp⟩

attribute [local instance] listedRows

abbrev FieldBlock (V : Type) [AddCommGroup V] [Module Scalar V] := Submodule Scalar (Row → V)
abbrev MarkArray (ι V : Type) [AddCommGroup V] [Module Scalar V] := ι → FieldBlock V

def diagonalMap (V : Type) [AddCommGroup V] [Module Scalar V] : V →ₗ[Scalar] (Row → V) :=
  LinearMap.pi (fun _ => LinearMap.id)

theorem diagram_injective (V : Type) [AddCommGroup V] [Module Scalar V] : Function.Injective (diagonalMap V) :=
  fun _ _ h => congrFun h Row.ref

variable {ι V : Type} [AddCommGroup V] [Module Scalar V]

def repeatInput (s : (ι → Submodule Scalar V)) : MarkArray ι V := fun i => (s i).map (diagonalMap V)

def constraint (u : Row → (ι → Submodule Scalar V)) (r : Row) : MarkArray ι V :=
  fun i => (u r i).comap (LinearMap.proj r)

theorem restricted_input (u : Row → (ι → Submodule Scalar V)) (s : (ι → Submodule Scalar V)) (r : Row) :
    repeatInput s ⊓ constraint u r = repeatInput (s ⊓ u r) := by
  funext i
  ext x
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp (show x ∈ repeatInput s i from h.1)
    exact Submodule.mem_map.mpr ⟨y, ⟨hy,h.2⟩, rfl⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp (show x ∈ repeatInput (s ⊓ u r) i from h)
    exact ⟨Submodule.mem_map.mpr ⟨y,hy.1,rfl⟩, hy.2⟩

theorem meet_membership (u : Row → (ι → Submodule Scalar V)) (rs : List Row) (i : ι) (x : Row → V)
    (mem : ∀ r ∈ rs, x r ∈ u r i) : x ∈ meet (constraint u) rs i := by
  induction rs with
  | nil => exact Submodule.mem_top
  | cons r rs ih =>
    exact ⟨mem r (by simp), ih (fun s hs => mem s (by simp [hs]))⟩

theorem disjoint_constraints (u : Row → (ι → Submodule Scalar V)) (r : Row) (rs : List Row) (fresh : r ∉ rs) :
    constraint u r ⊔ meet (constraint u) rs = ⊤ := by
  funext i
  refine top_unique ?_
  intro x _
  let y : Row → V := fun s => if r = s then x r else 0
  refine Submodule.mem_sup.mpr ⟨x-y, ?_, y, ?_, sub_add_cancel _ _⟩
  · change x r - y r ∈ u r i
    simp [y]
  · apply meet_membership
    intro s hs
    have ne : r ≠ s := by rintro rfl; contradiction
    simp [y,ne]

theorem complete_row (u : Row → (ι → Submodule Scalar V)) (r : Row) :
    constraint u r ⊔ repeatInput ⊤ = ⊤ := by
  funext i
  refine top_unique ?_
  intro x _
  let y := diagonalMap V (x r)
  refine Submodule.mem_sup.mpr ⟨x-y, ?_, y, ?_, sub_add_cancel _ _⟩
  · change x r - x r ∈ u r i
    simp
  · exact Submodule.mem_map.mpr ⟨x r,Submodule.mem_top,rfl⟩

variable [Fintype ι] [FiniteDimensional Scalar V] (v : ι → ℝ)
    {d : Measure (ι → Submodule Scalar V)}
    (dims : ∀ s, d.d s = ∑ i, v i * (finrank Scalar (s i) : ℝ))
    (u : Row → ι → Submodule Scalar V)

def arrayRank (a : MarkArray ι V) := ∑ i, v i * (finrank Scalar (a i) : ℝ)

omit [FiniteDimensional Scalar V] in
include dims in
theorem repeat_dim (s : ι → Submodule Scalar V) : arrayRank v (repeatInput s) = d.d s := by
  rw [dims, arrayRank]
  refine Finset.sum_congr rfl fun i _ => ?_
  have dim : finrank Scalar (repeatInput s i) = finrank Scalar (s i) :=
    (Submodule.equivMapOfInjective _ (diagram_injective V) (s i)).finrank_eq.symm
  rw [dim]

include dims in
def fieldArray : FieldRows d u (MarkArray ι V) where
  rank := arrayRank v
  modular a b := by
    unfold arrayRank
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sup_apply,Pi.inf_apply,← mul_add,← Nat.cast_add,
      Submodule.finrank_sup_add_finrank_inf_eq]
  coord := constraint u
  diag := repeatInput
  preserve := repeat_dim v dims
  restrict := restricted_input u

theorem coord_increment (r : Row) (rs : List Row) (fresh : r ∉ rs) :
    let f := fieldArray v dims u
    f.rank (meet f.coord rs) - f.rank (meet f.coord (r :: rs)) = 1 - d.d (u r) := by
  let f := fieldArray v dims u
  have a := f.modular (f.coord r) (meet f.coord rs)
  have b := field_gain f [r]
  have span : f.coord r ⊔ f.diag ⊤ = ⊤ := complete_row u r
  have join : f.coord r ⊔ meet f.coord rs = ⊤ := disjoint_constraints u r rs fresh
  rw [join] at a
  simp only [q, meet, inf_top_eq, span] at b
  change f.rank _ - f.rank (f.coord r ⊓ meet f.coord rs) = 1 - d.d (u r)
  linarith

end
end History
