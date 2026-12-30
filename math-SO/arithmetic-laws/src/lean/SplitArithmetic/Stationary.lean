import SplitArithmetic.Assemble

/-! The stationary lattice has the prescribed rank. The returning
differences split off integrally by reading their own coordinates.
This excludes a finite-index enlargement as well as extra rank. -/
namespace SplitArithmetic.Build
open Module Matrix
variable {ρ Q G : Type} [Fintype ρ] [DecidableEq ρ] [AddCommGroup G]

omit [DecidableEq ρ] in
theorem retract {ι : Type} [Fintype ι] {B : Col ι →ₗ[ℤ] Col ι}
    {D : Col ρ →ₗ[ℤ] Col ι} (E : Col ι →ₗ[ℤ] Col ρ)
    (a : ∀ x, B (D x) = 0) (b : ∀ x, E (D x) = x)
    (v : finrank ℤ B.ker = Fintype.card ρ) : D.range = B.ker := by
  let f := E ∘ₗ B.ker.subtype
  have s : Function.Surjective f := fun y => ⟨⟨D y,a y⟩,b y⟩
  have h := f.finrank_range_add_finrank_ker
  rw [v, LinearMap.range_eq_top.mpr s,finrank_top,finrank_pi] at h
  have l : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact a y
  intro z
  have e : (⟨D (E x),a _⟩ : B.ker) = ⟨x,z⟩ := l (b (E x))
  exact ⟨E x,congrArg Subtype.val e⟩

namespace Plan
variable {h : ℕ} [DecidableEq Q] [Fintype Q] (P : Plan Q (Option ρ) h)

def diffs : Col ρ →ₗ[ℤ] Col P.Names :=
  weights fun i => piece (P.back (some i)) - piece (P.back none)

def coords : Col P.Names →ₗ[ℤ] Col ρ :=
  LinearMap.pi fun i => LinearMap.proj (P.back (some i))

omit [Fintype Q] in
theorem reads_diffs : P.coords ∘ₗ P.diffs = LinearMap.id := by
  apply linear_columns
  intro i
  rw [LinearMap.comp_apply,diffs,weights_single]
  funext j
  change (piece (P.back (some i)) - piece (P.back none)) (P.back (some j)) = piece i j
  simp [piece_at,back]

variable [Nonempty Q]

theorem identical (x : Option ρ) :
    relations P.matrix (piece (P.back x)) = -block (P.branch none 0 (P.extra none)) := by
  rw [relations_at,boundary,show P.matrix *ᵥ piece (P.back x) =
    block (P.children (P.back x)) from Matrix.mulVec_single_one _ _,back,children,
    block_insert (P.back_sep _)]
  rw [back]
  abel

theorem stationary : relations P.matrix ∘ₗ P.diffs = 0 := by
  apply linear_columns
  intro i
  rw [LinearMap.comp_apply,diffs,weights_single,map_sub,identical,identical,sub_self]
  rfl

theorem stationary_basis {q : P.Reading G} (a : Presents P.matrix q)
    (n : finrank ℤ G = Fintype.card ρ) : P.diffs.range = (relations P.matrix).ker :=
  retract P.coords (LinearMap.congr_fun P.stationary)
    (LinearMap.congr_fun P.reads_diffs) ((rank_balance a).trans n)

theorem realizes_mark {q : P.Reading G} (a : Presents P.matrix q)
    (n : finrank ℤ G = Fintype.card ρ) {w : Col ρ →ₗ[ℤ] G}
    (u : ∀ i, P.readR q (some i) - P.readR q none = w (piece i)) :
    Realizes P.matrix q w.range := by
  have e : q ∘ₗ P.diffs = w := by
    apply linear_columns
    intro i
    rw [LinearMap.comp_apply,diffs,weights_single,map_sub]
    exact u i
  refine ⟨a,?_⟩
  rw [← P.stationary_basis a n,← e,LinearMap.range_comp]

end Plan
end SplitArithmetic.Build
