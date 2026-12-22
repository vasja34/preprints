module

public import UnaryHeights.Construction.Assembly

@[expose] public section

noncomputable section
namespace GaussianModel
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Matrix
open scoped ENNReal
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

-- Eliminate the existential weights of A5 for any single added column.
theorem forced_weights (v : Matrix ρ (Fin 1) ℤ) (d : ρ → ℝ) (e : Fin 1 → ℝ)
    (w : Matrix ρ (ρ ⊕ Fin 1) ℝ)
    (h : IsRowAllocation (fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim d e) w) :
    logWeightPlusEntropy (fromCols (1 : Matrix ρ ρ ℤ) v) w =
    ∑ j, (Real.binEntropy (d j) + (1 - d j) * Real.log |(v j 0 : ℝ)|) := by
  apply Finset.sum_congr rfl
  intro j _
  have off (r s : ρ) (ne : r ≠ s) : w r (.inl s) = 0 :=
    h.supp _ _ (by simp [fromCols, ne])
  have diag : w j (.inl j) = d j := by
    have eq := h.col (.inl j)
    rw [Finset.sum_eq_single j (fun i _ hi => off i j hi) (by simp)] at eq
    exact eq
  have last : w j (.inr 0) = 1 - d j := by
    have eq := h.row j
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_eq_single j
      (fun i _ hi => off j i hi.symm) (by simp), diag] at eq
    exact eq_sub_of_add_eq' eq
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Finset.sum_eq_single j]
  · change w j (.inl j) * Real.log |((1 : Matrix ρ ρ ℤ) j j : ℝ)| + _ +
        (w j (.inr 0) * Real.log |(v j 0 : ℝ)| + Real.negMulLog (w j (.inr 0))) = _
    rw [diag, last, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp
    ring
  · intro i _ hi
    simp [off j i hi.symm]
  · simp

theorem column_bound (A : ArithmeticGaussianGeometry) (U : ρ → A.M.Sub Unit) (v : Matrix ρ (Fin 1) ℤ)
    (adm : ∀ j, U j ∈ A.toGaussianGeometry.stepSubspaces)
    (full : BinaryForms.piSubspace U ⊔ Sub.columnImage (fun j => (v j 0 : ℚ)) ⊤ = (⊤ : A.M.Sub ρ)) :
    ∑' p : Nat.Primes, ENNReal.ofReal (Real.log p.val) *
      (A.pl p).T.rel (A.realize p (⊤ : A.M.Sub ρ))
        (A.realize p (BinaryForms.piSubspace U) ⊔ Sub.columnImage (fun j => v j 0) (A.pl p).T.o) ≤
    ENNReal.ofReal (∑ j, (Real.binEntropy (FiniteMassSubmoduleSystem.rank (M := A.M) (U j)) +
      (1 - FiniteMassSubmoduleSystem.rank (M := A.M) (U j)) * Real.log |(v j 0 : ℝ)|)) := by
  let S (n : ℕ) : A.M.Sub ρ := if n = 0 then BinaryForms.piSubspace U else ⊤
  obtain ⟨w,h,e⟩ := A.primeDefectBound 1 U v S adm (by simp [S]) (by
    intro i
    fin_cases i
    simpa [S] using full.symm) (by simp [S])
  rw [forced_weights _ _ _ _ h] at e
  simpa [Fin.sum_univ_one,S] using e

theorem entropy_bound (U : ρ → omega.M.Sub Unit) (adm : ∀ j, U j ∈ omega.toGaussianGeometry.stepSubspaces)
    (full : BinaryForms.piSubspace U ⊔ Sub.columnImage (fun _ => (1 : ℚ)) ⊤ = (⊤ : omega.M.Sub ρ)) :
    ∑' p : Nat.Primes, ENNReal.ofReal (Real.log p.val) *
      (omega.pl p).T.rel (omega.realize p (⊤ : omega.M.Sub ρ))
        (omega.realize p (BinaryForms.piSubspace U) ⊔ Sub.columnImage (fun _ => (1 : ℤ)) (omega.pl p).T.o) ≤
    ENNReal.ofReal (∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (M := omega.M) (U j))) := by
  simpa using column_bound omega U (Matrix.of fun _ _ => 1) adm (by simpa using full)

end GaussianModel
