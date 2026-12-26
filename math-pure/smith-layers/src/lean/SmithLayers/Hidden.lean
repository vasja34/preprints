module

public import SmithLayers.Shared

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I : Type} [Fintype I] [DecidableEq I]
include h

/-- Through depth n the whole directed cost curve may agree even with
    the intersection fixed. The two identity readings have different jobs. -/
theorem same_records (U : D.q.M.Sub I) (positive : 0 < dim D.q.M U) (n : ℕ) :
    let S := graph D U 0
    let T := graph D U ((p.val : ℤ)^n)
    let Z : D.q.M.Sub (I ⊕ I) := ⊥
    S ⊓ T = S ⊓ Z ∧ dim D.q.M T ≠ dim D.q.M Z ∧
    ∀ i ≤ n, record p (pureInput T) (pureInput S) i =
      record p (pureInput Z) (pureInput S) i := by
  intro S T Z
  have z : dim D.q.M Z = 0 := D.q.M.rel_eq_zero_of_le le_rfl
  unfold S T
  refine ⟨(graph_disjoint U (prime_nonzero p n)).trans (by unfold Z; simp),?_,?_⟩
  · rw [graph_dim,z]; exact positive.ne'
  intro i e
  rw [show Z = ⊥ from rfl,(missing_mass h p _ i).1,cutoff h p,pure_value,pure_value,
    graph_depth h p _ _ (prime_nonzero p n),prime_order,Nat.sub_eq_zero_of_le e,Nat.cast_zero,
    zero_mul]

theorem depth_four (U : D.q.M.Sub I) (k : ℕ) :
    let S := graph D U 0
    let T := graph D U ((p.val : ℤ)^k)
    (full D p (mixed (I ⊕ I) ((p.val:ℤ)^4)) (S.directSum T),
       record p (pureInput T) (pureInput S) 4) =
    ((↑(min 4 k) : ℝ≥0∞) * dim D.q.M U, (↑(4-k) : ℝ≥0∞) * dim D.q.M U) := by
  intro S T
  unfold S T
  rw [graphs_in_block h,cutoff h,pure_value,pure_value,
    graph_depth h p _ _ (prime_nonzero p k),prime_order]

def probeRow (I : Type) [DecidableEq I] (a b : ℤ) :=
  Matrix.fromCols (mulId I a) (mulId I b)

open Classical in
theorem probe_row (U : D.q.M.Sub I) (a b t : ℤ) :
    reading D p (probeRow I a b) (graph D U t) =
      if (p.val:ℤ) ∣ a + b*t then 0 else dim D.q.M U := by
  have e : probeRow I a b * Measure.slope I t = mulId I (a+b*t) := by
    rw [probeRow,Measure.slope,Matrix.fromCols_mul_fromRows]
    simp only [mulId,Matrix.mul_one,Matrix.mul_smul,smul_comm t b,
      add_smul,mul_smul]
  rw [reading,graph,red_split h p (slope_split t),Sub.h_identity,← cast_product,e,cast_scalar_identity,
    dim,image_rel]
  split
  next z =>
    rw [(CharP.intCast_eq_zero_iff _ p.val _).mpr z,mulId,zero_smul,Sub.comap_submodule_eq_top]
    exact (D.special p).M.rel_eq_zero_of_le le_top
  next z =>
    rw [scalar_preimage _ _ (mt (CharP.intCast_eq_zero_iff _ p.val _).mp z)]
    exact reduction_dim h p U

theorem axes_only (U : D.q.M.Sub I) :
    let r := fun a b t => reading D three (probeRow I a b) (graph D U t)
    (r 1 0 1,r 0 1 1,r 1 (-1) 1) = (dim D.q.M U,dim D.q.M U,0) ∧
    (r 1 0 2,r 0 1 2,r 1 (-1) 2) = (dim D.q.M U,dim D.q.M U,dim D.q.M U) := by
  intro r
  unfold r
  simp only [probe_row h]
  norm_num [three]

end SmithLayers.Observer
