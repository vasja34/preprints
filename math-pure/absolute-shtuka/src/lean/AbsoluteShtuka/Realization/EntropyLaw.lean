module

public import AbsoluteShtuka.Realization.Analytic

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization.Spec
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Matrix
open scoped ENNReal
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def TransportPlan (v : Matrix ρ (Fin n) ℤ) (d : ρ → ℝ) (r : Fin n → ℝ)
    (w : Matrix ρ (Fin n) ℝ) : Prop :=
  (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧
  (∀ j, ∑ i, w j i = 1 - d j) ∧ (∀ i, ∑ j, w j i = r i)

def cost (d : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (w : Matrix ρ (Fin n) ℝ) : ℝ :=
  ∑ j, (Real.negMulLog (d j) + ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i)))

theorem remove_identity (v : Matrix ρ (Fin n) ℤ) (d : ρ → ℝ) (r : Fin n → ℝ)
    (W : Matrix ρ (ρ ⊕ Fin n) ℝ)
    (h : IsRowAllocation (fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim d r) W) :
    ∃ w, TransportPlan v d r w ∧ logWeightPlusEntropy (fromCols 1 v) W = cost d v w := by
  let w : Matrix ρ (Fin n) ℝ := of fun j i => W j (.inr i)
  have off (a b : ρ) (ne : a ≠ b) : W a (.inl b) = 0 :=
    h.supp _ _ (by simp [fromCols,ne])
  have diag (j : ρ) : W j (.inl j) = d j := by
    have e := h.col (.inl j)
    rw [Finset.sum_eq_single j (fun i _ ne => off i j ne) (by simp)] at e
    exact e
  refine ⟨w,⟨fun j i => h.nonneg j (.inr i),fun j i => h.supp j (.inr i),?_,
    fun i => h.col (.inr i)⟩,?_⟩
  · intro j
    have e := h.row j
    rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun i _ ne => off j i ne.symm)
      (by simp),diag] at e
    exact eq_sub_of_add_eq' e
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_sum_type, Finset.sum_eq_single j]
    · simp [diag,w,fromCols]
    · intro i _ ne
      simp [off j i ne.symm]
    · simp

def SatisfiesProductLaw (A : ArithmeticGaussianGeometry) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (U : ι → A.M.Sub Unit)
    (v : Matrix ι (Fin m) ℤ) (S : ℕ → A.M.Sub ι),
    (∀ j, ∃ x a, Good x ∧ U j = (A.F x).step a) →
    S 0 = BinaryForms.piSubspace U →
    (∀ i : Fin m, S (i+1) = S i ⊔ Sub.columnImage (fun j => (v j i : ℚ)) ⊤) →
    S m = ⊤ →
    ∃ w, TransportPlan v (fun j => rank (U j))
      (fun i => rank (S (i+1)) - rank (S i)) w ∧
    ∑' p : Nat.Primes, ENNReal.ofReal (Real.log p.val) * ∑ i : Fin m,
      (A.pl p).T.rel (A.realize p (S (i+1))) (A.realize p (S i) ⊔
          Sub.columnImage (fun j => v j i) (A.pl p).T.o) ≤
    ENNReal.ofReal (cost (fun j => rank (U j)) v w)

theorem product_all (A : ArithmeticGaussianGeometry) : SatisfiesProductLaw A := by
  intro ι _ _ m U v S hu h0 hs he
  obtain ⟨W,hw,bound⟩ := A.primeDefectBound m U v S hu h0 hs he
  obtain ⟨w,law,price⟩ := remove_identity v _ _ W hw
  rw [price] at bound
  exact ⟨w,law,bound⟩

#print axioms remove_identity
#print axioms product_all
end AbsoluteShtuka.Realization.Spec
