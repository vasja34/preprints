-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.IntegralIdentity

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework



variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def sumMemSubmodule {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def sigmaLabelledTensors (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem sum_identity_max_condition (T : ∀ i, (∀ v, W i v) → ℚ) : sumMemSubmodule T = ∑ i, sigmaLabelledTensors T i := by
  funext z
  simp only [sumMemSubmodule, sigmaLabelledTensors, Finset.sum_apply]

theorem dite_eq_left_gt (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    sigmaLabelledTensors T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem i_identity_sigma {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : sigmaLabelledTensors T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra hvImpl
  exact h (dite_eq_right fun hallImpl => hvImpl (hallImpl v))

theorem range_membership_sigma {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : sigmaLabelledTensors T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := i_identity_sigma h v
  exact ⟨(z v).2, rfl⟩

theorem sum_identity_sum_apply_gt [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    sumMemSubmodule T (fun v => ⟨i, x v⟩) = T i x := by
  rw [sum_identity_max_condition, Finset.sum_apply, Fintype.sum_eq_single i, dite_eq_left_gt]
  intro j hj
  by_contra hNeInProof
  exact hj (i_identity_sigma hNeInProof (Classical.arbitrary V)).symm

theorem exists_sum_identity_sum_apply {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : sumMemSubmodule T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [sum_identity_max_condition, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using range_membership_sigma hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem sum_identity_sigma [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    applyTensorMaps A (sumMemSubmodule T) = ∑ i, applyTensorMaps (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [sum_identity_max_condition, sum_identity_hres]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_identity_gt A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => range_membership_sigma]
  simp only [dite_eq_left_gt]

end ArithmeticProofFramework
