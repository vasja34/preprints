module

public import Borrowing.CellWeights
public import Borrowing.Deficits

@[expose] public section

/-! Integrating a product of cell densities gives a finite substochastic matrix. -/
noncomputable section
namespace Borrowing
open Finset Real MeasureTheory
variable {ι : Type*} [Fintype ι] (A B : Capacity ι)

def traffic (i j : ι) := ∫ s, A.mass i s * B.mass j s ∂ray

theorem traffic_finite (i j : ι) :
    Integrable (fun s => A.mass i s * B.mass j s) ray :=
  (A.finite i).mono_nonneg ((A.finite i).aestronglyMeasurable.mul
    (B.finite j).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => mul_nonneg (A.nonneg i s) (B.nonneg j s))
    (Filter.Eventually.of_forall fun s =>
      mul_le_of_le_one_right (A.nonneg i s) (capacity_le B j s))

theorem row_capacity (i : ι) : ∑ j, traffic A B i j ≤ 1 := by
  have hi : ∀ j ∈ univ, Integrable (fun s => A.mass i s * B.mass j s) ray :=
    fun j _ => traffic_finite A B i j
  unfold traffic
  rw [← integral_finsetSum _ hi]
  apply le_trans _ (A.bound i)
  apply integral_mono (integrable_finsetSum _ hi) (A.finite _)
  intro x
  dsimp only
  rw [← mul_sum]
  exact mul_le_of_le_one_right (A.nonneg i x) (B.sum_le x)

theorem traffic_admissible : Admissible (traffic A B) := by
  refine ⟨fun i j => integral_nonneg fun s => mul_nonneg (A.nonneg i s) (B.nonneg j s),
    row_capacity A B,?_⟩
  intro j
  have he : ∀ i, traffic A B i j = traffic B A j i := fun i => by
    unfold traffic
    simp_rw [mul_comm (A.mass i _)]
  simp_rw [he]
  exact row_capacity B A j

theorem integrated_score (u v : ι → ℝ) :
    let f := fun x => (∑ i, u i * A.mass i x) * (∑ j, v j * B.mass j x)
    Integrable f ray ∧ (∫ x, f x ∂ray) = ∑ i, ∑ j, u i * v j * traffic A B i j := by
  let F := fun i j x => u i * v j * (A.mass i x * B.mass j x)
  have hi : ∀ i, ∀ j ∈ univ, Integrable (F i j) ray :=
    fun i j _ => (traffic_finite A B i j).const_mul _
  have hf : ∀ i ∈ univ, Integrable (fun x => ∑ j, F i j x) ray :=
    fun i _ => integrable_finsetSum _ (hi i)
  have he : (fun x => (∑ i, u i * A.mass i x) * (∑ j, v j * B.mass j x)) =
      (fun x => ∑ i, ∑ j, F i j x) := by
    funext x
    rw [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold F; ring
  dsimp only
  rw [he]
  refine ⟨integrable_finsetSum _ hf,?_⟩
  rw [integral_finsetSum _ hf]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hi i)]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

variable [LinearOrder ι]
theorem traffic_score {u v : ι → ℝ} (hu : Antitone u) (hv : Antitone v)
    (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i) :
    ∑ i, ∑ j, u i * v j * traffic A B i j ≤ ∑ i, u i * v i := by
  obtain ⟨h1,h2,h3⟩ := completion (traffic_admissible A B)
  have hd : Admissible (completed (traffic A B)) := ⟨fun i j =>
    ((traffic_admissible A B).1 i j).trans (h1 i j),fun i => (h2 i).le,fun j => (h3 j).le⟩
  exact le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h1 i j) (mul_nonneg (hu0 i) (hv0 j)))
    (ordered_matching hu hv hu0 hv0 hd)

end Borrowing
