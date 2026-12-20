-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.Sigma

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework



variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
  {R : Subring ℚ}

def ProtectedConditionLabelledTensors (R : Subring ℚ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, (∀ v x y, A v x y ∈ R) ∧ S = applyTensorMaps A T

theorem top_iff_protected_sub {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : IsRationalTensorRestriction S T ↔ ProtectedConditionLabelledTensors ⊤ S T :=
  ⟨fun ⟨A, hA⟩ => ⟨A, fun _ _ _ => Subring.mem_top _, funext hA⟩, fun ⟨A, _, hA⟩ => ⟨A, congrFun hA⟩⟩

theorem bot_iff_protected_sub {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : MaxCondition S T ↔ ProtectedConditionLabelledTensors ⊥ S T := by
  refine ⟨fun ⟨A, hA⟩ => ⟨_, fun _ _ _ => intCast_mem _ _, funext hA⟩, fun ⟨A, hZImpl, hA⟩ => ?_⟩
  choose B hB using fun v x y => Subring.mem_bot.1 (hZImpl v x y)
  exact ⟨B, fun x => by simp only [hB, hA]⟩

theorem integral_iff_subring {T : (∀ v, X v) → ℚ} : Integral T ↔ ∀ x, T x ∈ (⊥ : Subring ℚ) := by
  simp only [Integral, Subring.mem_bot, eq_comm]

theorem r_membership_protected_sub {p : Prop} [Decidable p] {a b : ℚ} (ha : a ∈ R) (hb : b ∈ R) : (if p then a else b) ∈ R := by
  split_ifs <;> assumption

namespace ProtectedConditionLabelledTensors

variable [∀ v, Fintype (X v)]

protected theorem trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : ProtectedConditionLabelledTensors R S T)
    (h' : ProtectedConditionLabelledTensors R T U) : ProtectedConditionLabelledTensors R S U := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x z => sum_mem fun y _ => mul_mem (hA v x y) (hB v y z), sum_identity_labelled_tensors A B U⟩

protected theorem intermediate_field_gt {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (ha : ∀ v x, a v x ∈ R)
    (g : ∀ v, X v → Y v) (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : ProtectedConditionLabelledTensors R S T := by
  classical
  exact ⟨_, fun v x y => r_membership_protected_sub (ha v x) (zero_mem R), funext fun x => (h x).trans (prod_identity_labelled_tensors a g T x).symm⟩

theorem sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : ProtectedConditionLabelledTensors R S T :=
  ProtectedConditionLabelledTensors.intermediate_field_gt (fun _ _ => 1) (fun _ _ => one_mem R) g fun x => by rw [h, prod_const_one, one_mul]

theorem cast_succ_eq_last {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : ProtectedConditionLabelledTensors R S T := by
  obtain ⟨A, hA, hS⟩ : ProtectedConditionLabelledTensors R S S := sub' (fun _ x => x) fun _ => rfl
  refine ⟨fun v x y => A v x (e v y), fun v x y => hA v x _, ?_⟩
  rw [← funext h, ← sum_identity_gt A e he h0, ← hS]

protected theorem kronecker_map_eq_trace {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ProtectedConditionLabelledTensors R S T) (h' : ProtectedConditionLabelledTensors R S' T') :
    ProtectedConditionLabelledTensors R (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x y => mul_mem (hA v x.1 y.1) (hB v x.2 y.2), mul_identity_integral_identity A B T T'⟩

protected theorem integral_in_proof {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, ProtectedConditionLabelledTensors R (S i) (T i)) :
    ProtectedConditionLabelledTensors R (integralInProof S) (integralInProof T) := by
  choose A hA hS using h
  refine ⟨fun v x y => ∏ i, A i v (x i) (y i), fun v x y => prod_mem fun i _ => hA i v (x i) (y i), ?_⟩
  rw [← integral_identity_decidable_eq, ← funext hS]

protected theorem push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ProtectedConditionLabelledTensors R S T)
    (f : V → V') : ProtectedConditionLabelledTensors R (push f S) (push f T) := by
  classical
  obtain ⟨A, hA, rfl⟩ := h
  by_cases hT : T = 0
  · subst hT
    refine ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem R, ?_⟩
    rw [value_eq_zero_integral_identity]
    exact (value_eq_zero_integral_identity (X := fun _ : V' => ∀ v, X v) (Y := fun _ : V' => ∀ v, Y v) _).symm
  obtain ⟨y₀, -⟩ := Function.ne_iff.1 hT
  refine ⟨fun v' x y => ∏ v, if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0,
    fun v' x y => prod_mem fun v _ => r_membership_protected_sub (hA _ _ _) (r_membership_protected_sub (one_mem R) (zero_mem R)),
    funext fun x => ?_⟩
  rw [sum_identity_symm _ _ x (fun (y : ∀ v, Y v) v' v => if f v = v' then y v else y₀ v)]
  · refine sum_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    congr 1
    · refine prod_congr rfl fun v _ => ?_
      rw [Fintype.prod_eq_single (f v) fun v' hv' => by simp [hv'.symm]]
      simp
    · simp [push]
  · intro y y' hy
    funext v
    simpa using congrFun (congrFun hy (f v)) v
  · intro z hz _
    refine ⟨fun v => z (f v) v, funext fun v' => funext fun v => ?_⟩
    have hvImpl := prod_ne_zero_iff.1 (hz v') v (mem_univ v)
    by_cases hf : f v = v'
    · simp [hf]
    · simp only [hf, ite_false, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hvImpl ⊢
      exact hvImpl.symm

theorem z_mod_iff {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ProtectedConditionLabelledTensors R S T) (hT : ∀ y, T y ∈ R) (x) : S x ∈ R := by
  obtain ⟨A, hA, rfl⟩ := h
  exact sum_mem fun y _ => mul_mem (prod_mem fun v _ => hA v _ _) (hT y)

theorem order_dual_in_proof {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, ProtectedConditionLabelledTensors R (S i) (T i)) :
    ProtectedConditionLabelledTensors R (∑ i, S i) (sumMemSubmodule T) := by
  choose A hA hS using h
  refine ⟨fun v x z => A z.1 v x z.2, fun v x z => hA _ _ _ _, ?_⟩
  rw [sum_identity_sigma]
  exact sum_congr rfl fun i _ => hS i

theorem univ_sub [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] (T : (∀ v, Y v) → ℚ) :
    ProtectedConditionLabelledTensors R (sumMemSubmodule (X := fun _ : ι => Y) fun _ => T) (ArithmeticProofFramework.tensorKroneckerProduct (equalityTensor (A := ι) univ) T) := by
  refine sub' (fun _ z => (z.1, z.2)) fun z => ?_
  by_cases hz : ∀ u v, (z u).1 = (z v).1
  · obtain ⟨o⟩ := ‹Nonempty V›
    have : z = fun v => ⟨(z o).1, (z v).2⟩ := funext fun v => by rw [hz o v]
    rw [this, sum_identity_sum_apply_gt]
    simp [tensorKroneckerProduct, equalityTensor]
  · have h0 : sumMemSubmodule (X := fun _ : ι => Y) (fun _ => T) z = 0 := by
      by_contra hNeInProof
      obtain ⟨i, x, rfl⟩ := exists_sum_identity_sum_apply hNeInProof
      exact hz fun _ _ => rfl
    simp [h0, tensorKroneckerProduct, equalityTensor, hz]

protected theorem mpr_in_proof [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, ProtectedConditionLabelledTensors R (S i) T) : ProtectedConditionLabelledTensors R (∑ i, S i) (ArithmeticProofFramework.tensorKroneckerProduct (equalityTensor (A := ι) univ) T) :=
  (order_dual_in_proof (W := fun _ : ι => Y) h).trans (univ_sub T)

theorem sum_gt_protected_sub {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (ha : ∀ x t, a x t ∈ R) (G : A → (∀ v, X v) → ℚ) :
    ProtectedConditionLabelledTensors R (fun z => ∑ t, a (z u) t * G t z) (comapIdentityProdConstOneEmpty u G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨t₀⟩⟩
  · have : IsEmpty (∀ v, X v × A) := ⟨fun z => hA.elim (z u).2⟩
    exact ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem R, funext fun x => by simp [applyTensorMaps]⟩
  refine ⟨fun v x y => if y.1 = x then (if h : v = u then a (h ▸ x) y.2 else if y.2 = t₀ then 1 else 0) else 0,
    fun v x y => r_membership_protected_sub ?_ (zero_mem R), funext fun x => ?_⟩
  · split_ifs
    exacts [ha _ _, one_mem R, zero_mem R]
  rw [sum_identity_symm _ _ x (fun (t : A) v => (x v, if v = u then t else t₀))]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_eq_single u fun v hvImpl => by simp [hvImpl]]
    simp [comapIdentityProdConstOneEmpty]
  · intro t t' h
    simpa using congrFun h u
  · intro y hy _
    refine ⟨(y u).2, funext fun v => ?_⟩
    have hvImpl := hy v
    by_cases hu : v = u
    · subst hu
      ext <;> simp_all
    · ext <;> simp_all

end ProtectedConditionLabelledTensors

end ArithmeticProofFramework
