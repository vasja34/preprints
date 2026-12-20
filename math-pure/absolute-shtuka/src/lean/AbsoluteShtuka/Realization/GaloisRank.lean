module

-- Galois invariance of measured rank.
public import AbsoluteShtuka.Realization.SplitRank
public import AbsoluteShtuka.Realization.FirstLayer
public import AbsoluteShtuka.Realization.RankTests

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.BasisTensorProductTheory ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Ranks
variable {K L ι κ : Type} [Field K] [Fintype K] [Field L] [Algebra K L] [IsAlgClosed L]
  [Fintype ι] [Fintype κ]

section Finite
variable (E : IntermediateField K L) [FiniteDimensional K E]

def conjugate (j : ℕ) : E →ₐ[K] L :=
  E.val.comp (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ j).toAlgHom

def listing : Fin (Module.finrank K E) ≃ (E →ₐ[K] L) := by
  have : Finite E := Module.finite_of_finite K
  refine Equiv.ofBijective (fun i => conjugate E i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i j eq
    apply (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).1
    apply AlgEquiv.ext
    intro x
    exact E.val.injective (DFunLike.congr_fun eq x)
  · rw [Fintype.card_fin, AlgHom.card]

omit [IsAlgClosed L] in
theorem conjugate_succ (j : ℕ) (x : E) :
    conjugate E (j+1) x = (conjugate E j x) ^ Fintype.card K := by
  simp only [conjugate, AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,pow_succ',AlgEquiv.mul_apply]
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, map_pow]

omit [IsAlgClosed L] in
theorem conjugate_rank (M : FiniteMassSubmoduleSystem.{0} L) (U : M.Sub ι)
    (h : ∀ t : Matrix κ ι L, rank (M:=M) (U.map (t.map (· ^ Fintype.card K))) =
      rank (M:=M) (U.map t)) (t : Matrix κ ι E) (j : ℕ) :
    rank (M:=M) (U.map (t.map (conjugate E j))) =
      rank (M:=M) (U.map (t.map E.val)) := by
  induction j with
  | zero => simp only [conjugate, pow_zero]; rfl
  | succ j ih =>
    have e : t.map (conjugate E (j+1)) = (t.map (conjugate E j)).map (· ^ Fintype.card K) :=
      Matrix.ext fun _ _ => conjugate_succ E j _
    rw [e,h,ih]

theorem restriction_rank (M : FiniteMassSubmoduleSystem.{0} L) (U : M.Sub ι)
    (h : ∀ t : Matrix κ ι L, rank (M:=M) (U.map (t.map (· ^ Fintype.card K))) =
      rank (M:=M) (U.map t)) (t : Matrix κ ι E) :
    rank (M:=M) ((Sub.pi fun _ : Fin (Module.finrank K E) => U).map
      ((restrictScalarsMatrix (Module.finBasis K E) t).map (algebraMap K L))) =
      (Module.finrank K E : ℝ) * rank (M:=M) (U.map (t.map E.val)) := by
  rw [rank_split M _ (listing E)]
  change (∑ j : Fin (Module.finrank K E),
    rank (M:=M) (U.map (t.map (conjugate E j.val)))) = _
  simp only [conjugate_rank E M U h, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
end Finite

section Prime
variable {A : ArithmeticGaussianGeometry} (p : Nat.Primes)
local instance : Fact p.val.Prime := ⟨p.2⟩

theorem integral_presentation (t : Matrix κ ι (AlgebraicClosureZMod p)) :
    ∃ (d : ℕ) (_ : 0 < d) (u : Matrix (κ × Fin d) (ι × Fin d) ℤ),
      ∀ B : ArithmeticGaussianGeometry, FixedRanks B → ∀ S : B.M.Sub ι,
        (d : ℝ) * rank (M:=(B.res p).M) ((B.red p S).map t) =
        (B.pl p).T.localRank ((B.realize p (Sub.pi fun _ : Fin d => S)).map u) := by
  obtain ⟨E,hE,s,_,rfl⟩ := exists_matrix_over_finite_subextension t (⊥ : IntermediateField (ZMod p) (AlgebraicClosureZMod p))
  let d := Module.finrank (ZMod p) E
  let v := restrictScalarsMatrix (Module.finBasis (ZMod p) E) s
  obtain ⟨u,eu⟩ : ∃ u : Matrix (κ × Fin d) (ι × Fin d) ℤ,
      intMatrixCast (AlgebraicClosureZMod p) u = v.map (algebraMap (ZMod p) (AlgebraicClosureZMod p)) := by
    refine ⟨Matrix.of fun i j => (ZMod.intCast_surjective (v i j)).choose, ?_⟩
    ext i j
    exact (map_intCast (algebraMap (ZMod p) (AlgebraicClosureZMod p)) _).symm.trans
      (congrArg _ (ZMod.intCast_surjective (v i j)).choose_spec)
  refine ⟨d,Module.finrank_pos,u,fun B h S => ?_⟩
  rw [← integer_rank, B.red_eq_submodule_system, eu]
  exact (restriction_rank E (B.res p).M (B.red p S)
    (fun t => by rw [ZMod.card]; exact h p t S) s).symm

#print axioms listing
#print axioms conjugate_rank
#print axioms restriction_rank
#print axioms integral_presentation
end Prime
end AbsoluteShtuka.Realization
