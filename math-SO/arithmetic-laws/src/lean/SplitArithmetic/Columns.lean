import SplitArithmetic.Corner

/-! Two finite checks for a system of coordinates. Generator equations
test the relations. Their converse may be checked by an explicit
integral witness on each column or by the quotient itself. -/
namespace SplitArithmetic
open Matrix

variable {ι : Type} [Fintype ι] {P : ArrayZ ι} {q : Label ι}
variable {G : Type} [AddCommGroup G]

def weights (v : ι → G) : Col ι →ₗ[ℤ] G where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, smul_smul]

def axes (u e : G) : Plane →ₗ[ℤ] G where
  toFun x := x.1 • u + x.2 • e
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [smul_add, smul_smul]

def relations (P : ArrayZ ι) : Col ι →ₗ[ℤ] Col ι := LinearMap.id - P.mulVecLin

theorem relations_at (x : Col ι) : relations P x = boundary P x := rfl

def project (P : ArrayZ ι) := (LinearMap.range (relations P)).mkQ

theorem rel_zero (P : ArrayZ ι) (x : Col ι) : project P (boundary P x) = 0 := by
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

theorem q_project (P : ArrayZ ι) (x : Col ι) : project P x = project P (P *ᵥ x) := by
  have h := rel_zero P x
  rwa [boundary, map_sub, sub_eq_zero] at h

variable [DecidableEq ι]

theorem weights_single (v : ι → G) (i : ι) : weights v (piece i) = v i := by
  change ∑ j, piece i j • v j = v i
  simp [piece_at, ite_smul]

theorem linear_columns {f g : Col ι →ₗ[ℤ] G} (h : ∀ i, f (piece i) = g (piece i)) :
    f = g := by
  apply LinearMap.ext
  intro x
  have he : ∑ i, x i • piece i = x := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.univ_sum_single x)
    intro i _
    rw [piece, ← Pi.single_smul', smul_eq_mul, mul_one]
  calc
    f x = f (∑ i, x i • piece i) := congrArg f he.symm
    _ = g (∑ i, x i • piece i) := by
      simp only [map_sum, map_zsmul, h]
    _ = g x := congrArg g he

theorem chart_by_columns (u e : Col ι) (ha : q u = right) (hb : q e = up)
    (hr : ∀ i, q (P.col i) = q (piece i))
    (hi : ∀ i, project P (piece i) = axes (project P u) (project P e) (q (piece i))) :
    Chart P q := by
  constructor
  · intro v
    exact ⟨v.1 • u + v.2 • e, by
      rw [map_add, map_zsmul, map_zsmul, ha, hb]
      ext <;> simp [right, up]⟩
  intro x
  constructor
  · intro h
    have eq : project P = axes (project P u) (project P e) ∘ₗ q := linear_columns hi
    have g : project P x = 0 := by rw [eq, LinearMap.comp_apply, h, map_zero]
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp g
    exact ⟨z,hz.symm⟩
  rintro ⟨z, rfl⟩
  have eq : q ∘ₗ P.mulVecLin = q := linear_columns (fun i => by
    rw [LinearMap.comp_apply, mulVecLin_apply, piece, mulVec_single_one]
    exact hr i)
  rw [boundary, map_sub, sub_eq_zero]
  exact congrArg (fun f : Label ι => f z) eq.symm

theorem relations_test (P : ArrayZ ι) (i : ι) :
    project P (piece i) = project P (P.col i) := by
  simpa [piece] using q_project P (piece i)

end SplitArithmetic
