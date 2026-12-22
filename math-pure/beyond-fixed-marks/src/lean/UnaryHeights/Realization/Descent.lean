module

public import UnaryHeights.Realization.Split
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.FromRowsFromCols
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RelIdentity

@[expose] public section

noncomputable section
namespace IntegralRealization
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.BasisTensorProductTheory Matrix
open RankConstruction (FixedRanks)

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem reduction_blocks (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (U : J → A.M.Sub ι) :
    A.red p (Sub.pi U) = Sub.pi (fun j => A.red p (U j)) := by
  refine eq_of_le_of_rank_ge (M := (A.res p).M) ?_ ?_
  · intro x hx
    refine submodule_system_iff.2 fun j => ?_
    have h := (A.map_red_le_and_rel_le p (selImpl ℤ (fun i : ι => (i,j))) (Sub.pi U)).1
    rw [InfAssocFromRowsTheory.sel_identity_from_rows_from_cols,InfAssocFromRowsTheory.sel_identity_from_rows_from_cols,RelAddEdistTheory.map_matrix_eq_product_submodules] at h
    exact h (sel_iff.2 ⟨x,hx,rfl⟩)
  · simp only [submodule_system_sub_low_sub, A.rank_red, le_refl]

section Embeddings
variable {K F L : Type} [Field K] [Fintype K] [Field F] [Algebra K F] [FiniteDimensional K F]
  [Field L] [Algebra K L] [IsAlgClosed L]

def embeddings (f : F →ₐ[K] L) : Fin (Module.finrank K F) ≃ (F →ₐ[K] L) := by
  letI : Finite F := Module.finite_of_finite K
  refine Equiv.ofBijective (fun j => f.comp (FiniteField.frobeniusAlgHom K F ^ j.val)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_,by rw [Fintype.card_fin,AlgHom.card]⟩
  intro i j h
  apply (FiniteField.bijective_frobeniusAlgHom_pow K F).1
  ext x
  exact f.injective (DFunLike.congr_fun h x)

omit [FiniteDimensional K F] [IsAlgClosed L] in
theorem iterates (f : F →ₐ[K] L) {M : FiniteMassSubmoduleSystem.{0} L} (T : M.Sub ι)
    (h : ∀ t : Matrix κ ι L, FiniteMassSubmoduleSystem.rank (M := M) (T.map (t.map fun x => x ^ Fintype.card K)) =
      FiniteMassSubmoduleSystem.rank (M := M) (T.map t)) (t : Matrix κ ι F) (n : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) (T.map (t.map (f.comp (FiniteField.frobeniusAlgHom K F ^ n)))) =
      FiniteMassSubmoduleSystem.rank (M := M) (T.map (t.map f)) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    refine Eq.trans ?_ ih
    rw [← h (t.map (f.comp (FiniteField.frobeniusAlgHom K F ^ n)))]
    congr 2
    ext k i
    simp [pow_succ',FiniteField.coe_frobeniusAlgHom]
end Embeddings

def test (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : A.M.Sub ι) :=
  FiniteMassSubmoduleSystem.rank (M := (A.res p).M) ((A.red p S).map t)

def ztest (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :=
  test A p (intMatrixCast _ t) S

-- The same integer matrix works simultaneously in every arithmetic model.
theorem descend (p : Nat.Primes) (t : Matrix κ ι (AlgebraicClosureZMod p)) :
    ∃ d : ℕ, 0 < d ∧ ∃ u : Matrix (κ × Fin d) (ι × Fin d) ℤ,
      ∀ A : ArithmeticGaussianGeometry, FixedRanks A → ∀ S : A.M.Sub ι,
      ztest A p u (Sub.pi fun _ : Fin d => S) = d * test A p t S := by
  let : Fact p.val.Prime := ⟨p.2⟩
  let L := AlgebraicClosure (ZMod p.val)
  obtain ⟨F,_,s,-,rfl⟩ := exists_matrix_over_finite_subextension t (⊥ : IntermediateField (ZMod p.val) L)
  let b := Module.finBasis (ZMod p.val) F
  let u := restrictScalarsMatrix b s
  let v := u.map fun x => (x.val : ℤ)
  refine ⟨_,Module.finrank_pos,v,?_⟩
  intro A frob S
  have he : intMatrixCast (ZMod p.val) v = u := by
    ext i j
    simp only [intMatrixCast, v, Matrix.map_apply,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hl : intMatrixCast (AlgebraicClosureZMod p) v = u.map (algebraMap (ZMod p.val) L) := by
    rw [← Arithmetic.AllDegreesForm.algebra_map_int_matrix_cast (K := ZMod p.val), he]
  unfold ztest test
  rw [reduction_blocks, hl, orbit_sum b (embeddings F.val)]
  have h (t' : Matrix κ ι L) : test A p (t'.map (fun x => x ^ Fintype.card (ZMod p.val))) S =
      test A p t' S := by
    rw [ZMod.card]
    exact frob p t' S
  have step (j : Fin (Module.finrank (ZMod p.val) F)) :
      test A p (s.map (embeddings F.val j)) S = test A p (s.map F.val) S :=
    iterates (M := (A.res p).M) F.val (A.red p S) h s j.val
  simp only [test] at step
  simp only [step, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end IntegralRealization
