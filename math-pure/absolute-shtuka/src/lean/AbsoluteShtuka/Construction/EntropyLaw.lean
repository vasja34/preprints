module

public import AbsoluteShtuka.Construction.GaussianLaws

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Laws
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Matrix
open scoped ENNReal BigOperators
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]

def Transport (v : Matrix ρ κ ℤ) (d : ρ → ℝ) (e : κ → ℝ) (w : Matrix ρ κ ℝ) : Prop :=
  (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧
  (∀ j, ∑ i, w j i = 1 - d j) ∧ ∀ i, ∑ j, w j i = e i

def entropyCost (v : Matrix ρ κ ℤ) (d : ρ → ℝ) (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, (-d j * Real.log (d j) +
    ∑ i, (w j i * Real.log |(v j i : ℝ)| + -(w j i) * Real.log (w j i)))

variable [DecidableEq ρ]
theorem remove_identity (v : Matrix ρ κ ℤ) (d : ρ → ℝ) (e : κ → ℝ)
    (w : Matrix ρ (ρ ⊕ κ) ℝ) (h : IsRowAllocation (fromCols 1 v) (Sum.elim d e) w) :
    let u : Matrix ρ κ ℝ := Matrix.of fun j i => w j (.inr i)
    Transport v d e u ∧ logWeightPlusEntropy (fromCols 1 v) w = entropyCost v d u ∧
      fromCols (diagonal d) u = w := by
  have off (r s : ρ) (ne : r ≠ s) : w r (.inl s) = 0 :=
    h.supp _ _ (by simp [fromCols,ne])
  have diag (j : ρ) : w j (.inl j) = d j := by
    have k := h.col (.inl j)
    rw [Finset.sum_eq_single j (fun i _ hi => off i j hi) (by simp)] at k
    exact k
  dsimp only
  refine ⟨⟨fun j i => h.nonneg j (.inr i),fun j i => h.supp j (.inr i),?_,
      fun i => h.col (.inr i)⟩,?_,?_⟩
  · intro j
    have k := h.row j
    rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun i _ hi => off j i hi.symm)
      (by simp),diag] at k
    exact eq_sub_of_add_eq' k
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_sum_type, Finset.sum_eq_single j]
    · simp [diag,Real.negMulLog]
    · intro i _ ne
      simp [off j i ne.symm]
    · simp
  · ext j i
    cases i with
    | inr i => rfl
    | inl i =>
      by_cases he : j = i
      · subst i
        simp [diag]
      · simp [diagonal, he, off j i he]

def globalCost (B : FieldData ℚ) (T : Nat.Primes → ClosedSubmoduleSystem)
    (sp : ∀ p, ∀ {ι} [Fintype ι], B.M.Sub ι →o (T p).Sub ι)
    {n : ℕ} (v : Matrix ρ (Fin n) ℤ) (S : ℕ → B.M.Sub ρ) : ℝ≥0∞ :=
  ∑' p : Nat.Primes, ENNReal.ofReal (Real.log p.val) * ∑ i : Fin n, (T p).rel (sp p (S (i+1)))
    (sp p (S i) ⊔ Sub.columnImage (fun j => v j i) (T p).o)

def cutsOf (B : FieldData ℚ) : Set (B.M.Sub Unit) := {U | ∃ x a, Admissible x ∧ U = (B.F x).step a}

def ProductLaw (B : FieldData ℚ) (T : Nat.Primes → ClosedSubmoduleSystem)
    (sp : ∀ p, ∀ {ι} [Fintype ι], B.M.Sub ι →o (T p).Sub ι) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (n : ℕ) (U : J → B.M.Sub Unit)
    (v : Matrix J (Fin n) ℤ) (S : ℕ → B.M.Sub J),
    (∀ j, U j ∈ cutsOf B) → S 0 = BinaryForms.piSubspace U →
    (∀ i : Fin n, S (i+1) = S i ⊔ Sub.columnImage (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, Transport v (fun j => rank (M := B.M) (U j))
        (fun i => rank (M := B.M) (S (i+1)) - rank (M := B.M) (S i)) w ∧
      globalCost B T sp v S ≤ ENNReal.ofReal (entropyCost v (fun j => rank (M := B.M) (U j)) w)

theorem product_verified (A : ArithmeticGaussianGeometry) :
    ProductLaw (dataOf A.toGaussianGeometry) (fun p => (A.pl p).T) A.realize := by
  intro J _ _ n U v S h h0 step last
  have adm (j : J) : U j ∈ A.toGaussianGeometry.stepSubspaces := by
    obtain ⟨x,a,hx,e⟩ := h j
    exact ⟨x,a,(eligible _).mp hx,e⟩
  obtain ⟨w,hw,bound⟩ := A.primeDefectBound n U v S adm h0 step last
  obtain ⟨g,cost,_⟩ := remove_identity _ _ _ _ hw
  rw [cost] at bound
  exact ⟨_,g,bound⟩

#print axioms remove_identity
#print axioms product_verified
end AbsoluteShtuka.Laws
