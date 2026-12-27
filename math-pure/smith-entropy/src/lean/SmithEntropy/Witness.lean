module

public import SmithEntropy.Opposite

@[expose] public section
noncomputable section

/-! A concrete instance of the product law on the constructed object, with no hypothesis of a lattice comparison. -/

namespace SmithEntropy.ArithmeticTest

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Laws
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def cuts (I : Support) (j : Bool) : object.q.M.Sub Unit :=
  if j then (object.q.F (down I)).step 0 else (object.q.F (up I)).step 0

theorem named (I : Support) (j : Bool) : cuts I j ∈ cutsOf object.q := by
  cases j
  · exact ⟨up I, 0,(eligible _).mpr (up_finite I),rfl⟩
  · exact ⟨down I, 0,(eligible _).mpr (down_finite I),rfl⟩

theorem sizes (I : Support) (live : up I ≠ PartitionPath.zero) (j : Bool) :
    rank (M := object.q.M) (cuts I j) = Diagonal.marks (1/2) j := by
  have h := halves AbsoluteShtuka.witness.toGaussianGeometry I live
  cases j
  · exact h.1
  · have e : Diagonal.marks (1/2) true = 1/2 := by norm_num [Diagonal.marks]
    rw [e]
    exact h.2

theorem named_pair (I : Support) (live : up I ≠ PartitionPath.zero) :
    IsCompl (cuts I false) (cuts I true) ∧
    stages object (cuts I) 1 = ⊤ ∧
    diagonalCost object (cuts I) ≤ ENNReal.ofReal (2 * Real.log 2) := by
  have h : IsCompl (cuts I false) (cuts I true) :=
    complementary AbsoluteShtuka.witness.toGaussianGeometry I live
  have e := endpoint object (cuts I) h.sup_eq_top
  refine ⟨h,e,?_⟩
  have bound := on_witness (cuts I) (1/2) (named I) (sizes I live) e
  rwa [Real.binEntropy_eq_log_two.mpr (by norm_num : (1:ℝ)/2 = 2⁻¹)] at bound

theorem on_bit :
    IsCompl (cuts bit false) (cuts bit true) ∧
    stages object (cuts bit) 1 = ⊤ ∧
    diagonalCost object (cuts bit) ≤ ENNReal.ofReal (2 * Real.log 2) :=
  named_pair bit binary_active

end SmithEntropy.ArithmeticTest
