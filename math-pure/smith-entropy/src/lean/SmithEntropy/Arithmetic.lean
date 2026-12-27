module

public import SmithEntropy.Cap
public import AbsoluteShtuka.Results.Construction

@[expose] public section
noncomputable section

/-! The diagonal constraint on the actual object. There is no map here declaring arbitrary rational subspaces to be filtration steps. -/

namespace SmithEntropy.ArithmeticTest

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Laws
open scoped ENNReal

variable {R : Type} [Fintype R] {n : ℕ}

theorem same_transport (v : Matrix R (Fin n) ℤ) (d : R → ℝ) (e : Fin n → ℝ)
    (T : Matrix R (Fin n) ℝ) :
    BudgetPlan v d e T ↔ Transport v d e T := Iff.rfl

theorem same_price (v : Matrix R (Fin n) ℤ) (d : R → ℝ) (T : Matrix R (Fin n) ℝ) :
    price v d T = entropyCost v d T := rfl

variable (D : Data) (U : Bool → D.q.M.Sub Unit)

def stages : ℕ → D.q.M.Sub Bool
  | 0 => BinaryForms.piSubspace U
  | _+1 => BinaryForms.piSubspace U ⊔ Sub.columnImage (fun _ => (1:ℚ)) ⊤

def diagonalCost := globalCost D.q D.T D.sp Diagonal.ones (stages D U)

theorem actual (law : ProductLaw D.q D.T D.sp) (t : ℝ)
    (named : ∀ j, U j ∈ cutsOf D.q)
    (dims : ∀ j, rank (M := D.q.M) (U j) = Diagonal.marks t j)
    (full : stages D U 1 = ⊤) :
    diagonalCost D U ≤ ENNReal.ofReal (2 * Real.binEntropy t) := by
  have step (i : Fin 1) : stages D U (i.val+1) =
      stages D U i.val ⊔ Sub.columnImage (fun j => (Diagonal.ones j i : ℚ)) ⊤ := by
    fin_cases i
    simp [stages,Diagonal.ones]
  obtain ⟨T,h,e⟩ := law 1 U Diagonal.ones (stages D U) named rfl step full
  have d : (fun j => rank (M := D.q.M) (U j)) = Diagonal.marks t := funext dims
  rw [d] at h e
  rw [← same_price,Diagonal.forced h.2.2.1] at e
  exact e

abbrev object := forget AbsoluteShtuka.witness

theorem on_witness (A : Bool → object.q.M.Sub Unit) (t : ℝ)
    (named : ∀ j, A j ∈ cutsOf object.q)
    (dims : ∀ j, rank (M := object.q.M) (A j) = Diagonal.marks t j)
    (full : stages object A 1 = ⊤) :
    diagonalCost object A ≤ ENNReal.ofReal (2 * Real.binEntropy t) :=
  actual object A AbsoluteShtuka.arithmetic.product t named dims full

theorem matching_pair {I J G : Type} [AddCommGroup G] [Finite G]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (g : Gluing I J G)
    (law : ProductLaw D.q D.T D.sp) (named : ∀ j, U j ∈ cutsOf D.q)
    (dims : ∀ j, rank (M := D.q.M) (U j) = Diagonal.marks (share I J) j)
    (full : stages D U 1 = ⊤)
    (comparison : ENNReal.ofReal g.charge ≤ diagonalCost D U) :
    g.Passes := by
  rw [g.criterion]
  have h := share_range I J
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (Real.binEntropy_nonneg h.1 h.2))).mp
      (comparison.trans (actual D U law _ named dims full))

end SmithEntropy.ArithmeticTest
