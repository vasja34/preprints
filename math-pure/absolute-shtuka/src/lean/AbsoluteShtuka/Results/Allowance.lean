module

public import AbsoluteShtuka.Results.Mass
public import AbsoluteShtuka.Results.Measurements

@[expose] public section


/-! A chain of length one. The cost bound has slack even for an exact half. -/
noncomputable section
namespace AbsoluteShtuka.Allowance
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Laws
open scoped ENNReal

def column : Matrix Unit (Fin 1) ℤ := fun _ _ => 1
def weights : Matrix Unit (Fin 1) ℝ := fun _ _ => 1/2
def chain (A : ArithmeticGaussianGeometry) : ℕ → A.M.Sub Unit
  | 0 => step A 0
  | _ + 1 => ⊤

theorem unit_column {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (U : M.Sub Unit) :
    Sub.columnImage (fun _ : Unit => (1 : R)) U = U :=
  (congrArg U.map (by ext; simp)).trans (Sub.matrix_eq_s U)

theorem eligible_chain (A : ArithmeticGaussianGeometry) :
    step A 0 ∈ cutsOf (forget A).q ∧
    chain A 0 = BinaryForms.piSubspace (fun _ : Unit => step A 0) ∧
    (∀ i : Fin 1, chain A (i+1) = chain A i ⊔
      Sub.columnImage (fun j => (column j i : ℚ)) ⊤) ∧ chain A 1 = ⊤ := by
  refine ⟨⟨path,0,(eligible path).mpr valid,rfl⟩,?_,?_,rfl⟩
  · change step A 0 = _
    simp only [BinaryForms.piSubspace, iInf_unique]
    exact (congrArg (step A 0).comap (by ext; simp) |>.trans
      (Sub.comap_one (step A 0))).symm
  · intro i
    simp [chain,column,unit_column]

theorem cost (A : ArithmeticGaussianGeometry) :
    Transport column (fun _ => rank (M := A.M) (step A 0))
      (fun i => rank (M := A.M) (chain A (i+1)) - rank (M := A.M) (chain A i)) weights ∧
    entropyCost column (fun _ => rank (M := A.M) (step A 0)) weights = Real.log 2 := by
  have mass : rank (M := A.M) (⊤ : A.M.Sub Unit) = 1 := A.mass
  constructor
  · refine ⟨by intro j i; norm_num [weights], by simp [column], ?_, ?_⟩
    · intro j
      simp [weights,half]
      norm_num
    · intro i
      simp [weights,chain,mass,half]
      norm_num
  · simp [entropyCost,half,column,weights]
    ring

theorem local_zero (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (i : Fin 1) :
    (A.pl p).T.rel (A.realize p (chain A (i+1)))
      (A.realize p (chain A i) ⊔ Sub.columnImage (fun j => column j i) (A.pl p).T.o) = 0 := by
  apply (A.pl p).T.rel_eq_zero_of_le
  apply le_sup_of_le_right
  rw [show (fun j => column j i) = (fun _ : Unit => (1 : ℤ)) from rfl, unit_column]
  exact Sub.n_identity (A.pl p).T.o ▸ (A.isPure_and_localRank_eq_rank p (chain A (i+1))).1.2.1

theorem global_zero (A : ArithmeticGaussianGeometry) :
    globalCost (forget A).q (forget A).T (forget A).sp column (chain A) = 0 := by
  unfold globalCost
  refine (tsum_congr (g := fun _ : Nat.Primes => (0 : ℝ≥0∞)) ?_).trans tsum_zero
  intro p
  exact (congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal (Real.log p.val) * a)
    (Finset.sum_eq_zero (s := Finset.univ) fun i _ => local_zero A p i)).trans (mul_zero _)

end AbsoluteShtuka.Allowance
