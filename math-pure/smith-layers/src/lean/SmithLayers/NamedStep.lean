module

public import AbsoluteShtuka.Results.Correspondence
public import SmithLayers.Fixed
public import SmithLayers.Maximum

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

open AbsoluteShtuka.Laws
set_option synthInstance.maxSize 1024

/-- All hypotheses are inhabited by the packaged construction. -/
theorem on_object :
    full object five (addition 4 Unit) (marksAt 4 object ⊤ 1) = 45 ∧
    full object two (addition 4 Unit) (marksAt 4 object ⊤ 1) = 43 ∧
    full object five (addition 4 Unit) (marksAt 4 object ⊤ 3) = 129 ∧
    full object two (addition 4 Unit) (marksAt 4 object ⊤ 3) = 127 :=
  displayed_costs (check_laws AbsoluteShtuka.Construction.omega)

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)

open AbsoluteShtuka.Correspondence in
theorem arbitrary_mass (r : ℝ) (a : 0 < r) (b : r < 1) :
    ∃ t : ℝ, ∀ D : Data, Arithmetic D → ∀ p : Nat.Primes, visible p → ∀ k : ℕ, 0 < k →
      (full D p (addition 4 Unit) (marksAt 4 D (AbsoluteShtuka.Correspondence.cut D t) k)).toReal =
        (42*k + (charge p : ℝ)) * r := by
  obtain ⟨t,u⟩ := uniform_values r a b
  refine ⟨t,fun D h p v k c => ?_⟩
  let X := AbsoluteShtuka.Correspondence.cut D t
  have m : (dim D.q.M X).toReal = r := (u D h p).1
  rw [(fixed_cost h p v X c (show 0 < 1 by decide)).1,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,m]
  push_cast
  rfl

include h

theorem half_step_cost (v : visible p) (k : ℕ) (c : 0 < k) :
    let U := AbsoluteShtuka.Correspondence.cut D 0
    ¬ FiniteDimensional ℚ U.val ∧
    ¬ FiniteDimensional (AlgebraicClosureZMod p) (D.red p U).val ∧
    (full D p (addition 4 Unit) (marksAt 4 D U k)).toReal = (42*k + (charge p : ℝ)) / 2 := by
  obtain ⟨s,t,r⟩ := AbsoluteShtuka.Correspondence.half_values D h p
  let X := AbsoluteShtuka.Correspondence.cut D 0
  have m : (dim D.q.M X).toReal = 1/2 := s.1
  refine ⟨t,r,?_⟩
  rw [(fixed_cost h p v X c (show 0 < 1 by decide)).1,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,m]
  push_cast
  ring

theorem all_primes_unbounded :
    ∀ m : ℕ, ∃ x ∈ attainedFull D p (⊤ : D.q.M.Sub Unit) (axis 4) (diagLine 4),
      (↑m : ℝ≥0∞) < x := by
  apply (unbounded_iff h p (presented 4) (diagonal_split 4)
    (quotient_smith (n:=4) (by decide))).mpr
  rw [quotient_matrix,cut_five.2.2.2.2.1,cut_five.1]
  decide


end SmithLayers.Tensor
