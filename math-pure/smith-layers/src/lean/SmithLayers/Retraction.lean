module

public import SmithLayers.Complement

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
theorem split_dim {K : Type} [Field K] (M : FiniteMassSubmoduleSystem.{0} K)
    {G : Matrix J I K} (s : Retracts G) (S : M.Sub I) :
    dim M (S.map G) = dim M S := by
  obtain ⟨L,l⟩ := s
  have a : (⊥ : M.Sub J).comap G = ⊥ := by
    apply bot_unique
    have b := Sub.monotone_setoid G (bot_le : (⊥ : M.Sub J) ≤ (⊥ : M.Sub I).comap L)
    rwa [Sub.comap_eq_v, l, Sub.comap_one] at b
  rw [dim, image_rel, a]
  rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem cast_minus (K : Type) [CommRing K] (G U : Matrix J I ℤ) :
    intMatrixCast K (G - U) = intMatrixCast K G - intMatrixCast K U :=
  Matrix.map_sub _ Int.cast_sub G U

theorem slope_split {K : Type} [CommRing K] (q : K) : Retracts (slope I q) :=
  ⟨Matrix.fromCols 1 0, by rw [slope, Matrix.fromCols_mul_fromRows]; simp⟩

include h

theorem sp_split {G : Matrix J I ℤ} (s : Retracts G) (S : D.q.M.Sub I) :
    D.sp p (S.map (intMatrixCast ℚ G)) = (D.sp p S).map G := by
  refine le_antisymm ?_ ((h.places p).image _ _)
  obtain ⟨L,l⟩ := s
  have a : intMatrixCast ℚ L * intMatrixCast ℚ G = 1 := by
    rw [← cast_product, l, cast_id]
  rw [Sub.comap_submodule_identity_kronecker_matrices a,
    Sub.comap_submodule_identity_kronecker_matrices l, ← cast_product,
    ← cast_id ℚ, ← cast_minus, ← top_inf_eq ((⊥ : D.q.M.Sub J).comap _),
    (h.places p).pullback, (h.places p).pullback, sp_zero h]
  exact inf_le_inf_right _ inf_le_right

omit [DecidableEq J] in
theorem red_split {G : Matrix J I ℤ} (s : Retracts G) (S : D.q.M.Sub I) :
    D.red p (S.map (intMatrixCast ℚ G)) =
      (D.red p S).map (intMatrixCast (AlgebraicClosureZMod p) G) := by
  symm
  apply FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge ((h.reductions p).defect G S).1
  have e : dim (D.special p).M (D.red p (S.map (intMatrixCast ℚ G))) =
      dim (D.special p).M ((D.red p S).map (intMatrixCast _ G)) := by
    rw [reduction_dim h, split_dim _ (s.cast ℚ), split_dim _ (s.cast _), reduction_dim h]
  exact (congrArg ENNReal.toReal e).le

theorem split_vanish {G : Matrix J I ℤ} (s : Retracts G) (S : D.q.M.Sub I) :
    full D p G S = 0 ∧ gap D p G S = 0 := by
  rw [full, gap, sp_split h p s, red_split h p s]
  exact ⟨(D.T p).rel_eq_zero_of_le le_rfl, (D.special p).M.rel_eq_zero_of_le le_rfl⟩

end SmithLayers.Measure
