import SymplecticTomography.Ambient
import SymplecticTomography.MarkedPaths
import SymplecticTomography.NamedWalks
import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowEqMatrix
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

/-! From the arithmetic object to readings. A marked pair has a bivariate
normal law, initially with unspecified coefficients. Identify them through
second moments before applying the angular formula. -/
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.FiniteMassSubmoduleSystem
open ProbabilityTheory Matrix MeasureTheory
namespace SymplecticTomography.Shtuka
open MarkedPaths Quadrant

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    {α : Type} [DecidableEq α] [Fintype α]

/-- The first relative index at the chosen prime. -/
def layer (U : A.M.Sub Unit) :=
  ((A.pl p).T.rel (A.realize p U) ((A.pl p).T.scale 1 ((A.pl p).T.o.pow Unit))).toReal

theorem layer_rank (U : A.M.Sub Unit) : layer A p U = rank (M := A.M) U :=
  (A.isPure_and_localRank_eq_rank p U).2

theorem same_place_value (q : Nat.Primes) (U : A.M.Sub Unit) :
    layer A p U = layer A q U := by rw [layer_rank, layer_rank]

def chart (A : ArithmeticGaussianGeometry) (α : Type) [DecidableEq α] [Fintype α] :=
  axes A.toGaussianGeometry (binary α)

theorem marked (u : Vec α) : Marked A.toGaussianGeometry ((chart A α).point u) :=
  genuine A.toGaussianGeometry (binary α) (WithLp.toLp 2 u)

theorem moments (x y : A.M.F) (hx : Marked A.toGaussianGeometry x)
    (hy : Marked A.toGaussianGeometry y) :
    ∃ l m r : ℝ, radius x ^ 2 = l^2 ∧ conePairing x y = l*m ∧ radius y ^ 2 = m^2+r^2 ∧
      ∀ a b : ℝ, layer A p (x.step a ⊓ y.step b) = bivariateGaussianTail l m r a b := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨l,m,r,h⟩ := A.normal u v hu hv
  obtain ⟨h₁,h₂,h₃⟩ := L2Filtration.pow_eq_matrix_central_limit_models
    (x := A.F u) (y := A.F v) (p := l) (q := m) (r := r) h
  exact ⟨l,m,r,h₁,h₂,h₃,fun a b => (layer_rank A p _).trans (h a b)⟩

theorem sign_convention (l m r a b : ℝ) :
    bivariateGaussianTail l m r a b = prob l m (-r) a b := by
  simp only [bivariateGaussianTail, prob, event, normal, neg_mul, sub_neg_eq_add]

/-- Prove the law for the rational meet as one object before specialization.
The Gaussian space on the right is used to evaluate a pair of cuts. -/
theorem joint_rank (u v : Vec α) (a b : ℝ) :
    layer A p (((chart A α).point u).step a ⊓ ((chart A α).point v).step b) =
      (stdGaussian (Ambient.Space α)).real (Ambient.halfspace u a ∩ Ambient.halfspace v b) := by
  obtain ⟨l,m,r,h₁,h₂,h₃,h⟩ := moments A p _ _ (marked A u) (marked A v)
  rw [← matrix_eq_pow, SignedAxes.point_pair] at h₁ h₃
  rw [SignedAxes.point_pair] at h₂
  rw [h, sign_convention]
  exact (Ambient.event_mass u v l m (-r) a b h₁.symm h₂.symm
    (by rw [neg_sq]; exact h₃.symm)).symm

theorem positive_rank (v : Vec α) :
    layer A p (((chart A α).point v).step 1) = tailRank (v ⬝ᵥ v) := by
  have h := joint_rank A p v v 1 1
  rw [inf_idem, Set.inter_self] at h
  exact h.trans (Ambient.positive v)

theorem angular_rank (v w : Vec α) :
    layer A p (((chart A α).point v).step 0 ⊓ ((chart A α).point w).step 0) =
      overlap v w 1 :=
  (joint_rank A p v w 0 0).trans (Ambient.angular v w)

def marking (ι : Type) [Fintype ι] [LinearOrder ι] :
    Marking ι A.M.F (A.M.Sub Unit) ((A.pl p).T.toSubmoduleSystem.Sub Unit) where
  embed := (chart A (Phase ι)).point
  cut x a := x.step a
  meet := (· ⊓ ·)
  specialize := A.realize p
  localRank := (A.pl p).T.localRank
  positive := positive_rank A p
  angular := angular_rank A p

end SymplecticTomography.Shtuka
