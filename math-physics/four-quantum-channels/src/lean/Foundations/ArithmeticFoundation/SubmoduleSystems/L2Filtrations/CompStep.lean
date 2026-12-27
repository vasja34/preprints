-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.L2Filtration
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.CellGt
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.SSupStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem iio_condition_filter_upwards (c : ℝ) : IsL2Filtration (L := L) fun a => if a ≤ c then ⊤ else ⊥ := LeIInfLeISupTheory.iio_condition_filter_upwards c
def const (c : ℝ) : L2Filtration L := ofIsL2Filtration (fun a => if a ≤ c then ⊤ else ⊥) (iio_condition_filter_upwards c)
theorem bot_gt_cell_gt (S : L) : IsL2Filtration fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  LeIInfLeISupTheory.bot_gt_cell_gt S
def ofLatticeElement (S : L) : L2Filtration L := ofIsL2Filtration (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (bot_gt_cell_gt S)
theorem step_gt_l2_filtrations (x : L2Filtration L) (c : ℝ) : IsL2Filtration fun a => x.step (a - c) := LeIInfLeISupTheory.step_gt_l2_filtrations x c
def shift (x : L2Filtration L) (c : ℝ) : L2Filtration L := ofIsL2Filtration (fun a => x.step (a - c)) (step_gt_l2_filtrations x c)
theorem const_identity_comp_step (t : ℝ≥0) (x : L2Filtration L) :
    IsL2Filtration fun a => if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : L2Filtration L).step_in_proof_l2_filtration
  · simpa only [ht, ite_false] using LeIInfLeISupTheory.step_gt_le_i_inf_le_i_sup_theory x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
def dilate (t : ℝ≥0) (x : L2Filtration L) : L2Filtration L :=
  ofIsL2Filtration (fun a => if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t)) (const_identity_comp_step t x)
theorem step_gt_of_is_l2_filtration (A : ℝ≥0) (x : L2Filtration L) :
    IsL2Filtration fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := LeIInfLeISupTheory.step_gt_of_is_l2_filtration A x
def truncate (A : ℝ≥0) (x : L2Filtration L) : L2Filtration L :=
  ofIsL2Filtration (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (step_gt_of_is_l2_filtration A x)
theorem step_gt_is_l2_filtration (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L) : IsL2Filtration fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  LeIInfLeISupTheory.step_gt_is_l2_filtration θ hδ x
def discretize (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L) : L2Filtration L :=
  ofIsL2Filtration (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (step_gt_is_l2_filtration δ θ hδ x)
theorem step_gt_comp_step {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : L2Filtration L) : IsL2Filtration fun a => f (x.step a) :=
  LeIInfLeISupTheory.step_gt_complete_rank_lattice f.mono (C := 1) (fun a b _ => by rw [hvImpl, hvImpl, one_mul]) ht
    (CompleteRankLattice.a_eq_bot (by rw [hvImpl, CompleteRankLattice.val_bot])) x
def mapRankPreserving {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : L2Filtration L) :
    L2Filtration L' := ofIsL2Filtration (fun a => f (x.step a)) (step_gt_comp_step f hvImpl ht x)
theorem step_gt_complete_rank_lattice {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ)
    (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : L2Filtration L) :
    IsL2Filtration fun a => f (x.step a) := LeIInfLeISupTheory.step_gt_complete_rank_lattice f.mono hvImpl ht hb x
def stepStepGt {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ)
    (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : L2Filtration L) :
    L2Filtration L' := ofIsL2Filtration (fun a => f (x.step a)) (step_gt_complete_rank_lattice f C hvImpl ht hb x)
theorem iio_gt (x y : L2Filtration L) :
    IsL2Filtration fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := LeIInfLeISupTheory.iio_gt x y
def convolution (x y : L2Filtration L) : L2Filtration L := ofIsL2Filtration (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (iio_gt x y)
structure PrimesPminLogPminData (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  rank_le_pow : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem cell_gt {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : IsL2Filtration fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.rank_le_pow.elim fun _ hC => LeIInfLeISupTheory.cell_gt h.mono hC x
def comp (φ : ℝ → ℝ) (h : PrimesPminLogPminData φ) (x : L2Filtration L) : L2Filtration L := ofIsL2Filtration (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (cell_gt h x)
theorem step_gt_bot_lt_step {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsL2Filtration fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := LeIInfLeISupTheory.step_gt_bot_lt_step s S β h
def algebraicIndependentAlgebraic {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : L2Filtration L :=
  ofIsL2Filtration (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (step_gt_bot_lt_step s S β h)
theorem step_gt_step (x y : L2Filtration L) : IsL2Filtration fun a => x.step a ⊔ y.step a := LeIInfLeISupTheory.step_gt_step x y
theorem step_gt_cell_gt (x y : L2Filtration L) : IsL2Filtration fun a => x.step a ⊓ y.step a := LeIInfLeISupTheory.step_gt_cell_gt x y
instance : Lattice (L2Filtration L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := L2Filtration.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := ofIsL2Filtration _ (step_gt_step x y)
  inf x y := ofIsL2Filtration _ (step_gt_cell_gt x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def isLocalRingResidueField (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem sub_le_mul_comp_step (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (isLocalRingResidueField b a S) - val (isLocalRingResidueField b a T) ≤ 1 * (val S - val T) := by
  have eval_bound_in_proof := (RealValuedLattice.rel_identity_add_le_add_le_directed_partial_sups (T ⊓ a) (S ⊓ a) b).trans (RealValuedLattice.rel_identity_add_le_add_le T S a)
  rw [RealValuedLattice.rank_distance_of_le h, RealValuedLattice.rank_distance_of_le (sup_le_sup_right (inf_le_inf_right a h) b)] at eval_bound_in_proof
  change val (S ⊓ a ⊔ b) - val b - (val (T ⊓ a ⊔ b) - val b) ≤ _
  linarith
def finrankBound (b a : L) [h : Fact (b ≤ a)] (x : L2Filtration L) : L2Filtration (Set.Icc b a) :=
  stepStepGt (isLocalRingResidueField b a) 1 (sub_le_mul_comp_step b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem const_eq_bot (c a : ℝ) : (const c : L2Filtration L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem step_eq_bot_comp_step (S : L) (a : ℝ) : (ofLatticeElement S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem nat_abs_eq_step (x : L2Filtration L) (c a : ℝ) : (x.shift c).step a = x.step (a - c) := rfl
theorem z_mod_eq_cone (t : ℝ≥0) (x : L2Filtration L) (a : ℝ) :
    (dilate t x).step a = if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t) := rfl
theorem eval_iff_eq_step {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (a : ℝ) : (dilate t x).step a = x.step (a / t) :=
  ite_eq_right ht
theorem step_identity (A : ℝ≥0) (x : L2Filtration L) (a : ℝ) :
    (truncate A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem inl_bound_eq_step (δ θ : ℝ) (hδ : 0 < δ) (x : L2Filtration L) (a : ℝ) :
    (discretize δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem step_identity_l2_filtrations {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (x : L2Filtration L) (a : ℝ) :
    (mapRankPreserving f hvImpl ht x).step a = f (x.step a) := rfl
theorem const_eq_top_comp_step {c a : ℝ} (h : a ≤ c) : (const c : L2Filtration L).step a = ⊤ := ite_eq_left h
theorem const_eq_bot_comp_step {c a : ℝ} (h : c < a) : (const c : L2Filtration L).step a = ⊥ := ite_eq_right h.not_ge
theorem step_eq_top (S : L) {a : ℝ} (h : a ≤ 0) : (ofLatticeElement S).step a = ⊤ := ite_eq_left h
theorem step_eq_s (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (ofLatticeElement S).step a = S := by
  rw [step_eq_bot_comp_step, ite_eq_right h₀.not_ge, ite_eq_left h₁]
theorem step_eq_bot_l2_filtrations (S : L) {a : ℝ} (h : 1 < a) : (ofLatticeElement S).step a = ⊥ := by
  rw [step_eq_bot_comp_step, ite_eq_right (by linarith), ite_eq_right h.not_ge]
@[simp] theorem nat_abs_eq_x (x : L2Filtration L) : x.shift 0 = x := by ext a; simp
theorem nat_abs_identity (x : L2Filtration L) (c d : ℝ) : (x.shift c).shift d = x.shift (c + d) := by
  ext a; simp only [nat_abs_eq_step]; congr 1; ring
@[simp] theorem step_identity_complete_rank_lattice {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C hvImpl ht hb) (x : L2Filtration L) (a : ℝ) :
    (stepStepGt f C hvImpl ht hb x).step a = f (x.step a) := rfl
theorem step_eq_iio_submodule_membership (x y : L2Filtration L) (c : ℝ) :
    (convolution x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem comp_step (φ : ℝ → ℝ) (h : PrimesPminLogPminData φ) (x : L2Filtration L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem step_identity_univ_top_identity {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (algebraicIndependentAlgebraic s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem step_identity_l2_filtration (x y : L2Filtration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem step_identity_comp_step (x y : L2Filtration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem finrank_bound_eq_step (b a : L) [Fact (b ≤ a)] (x : L2Filtration L) (c : ℝ) : ((finrankBound b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem x_eq_y_comp_step {x y : L2Filtration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) : x = y :=
  L2Filtration.ext (funext fun a => le_antisymm (LeIInfLeISupTheory.step_bound_in_proof_s_sup_step hD (fun b hb => (h b hb).le) a)
    (LeIInfLeISupTheory.step_bound_in_proof_s_sup_step hD (fun b hb => (h b hb).ge) a))
theorem c_bound_comp_step {x y : L2Filtration L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) : x ≤ y :=
  LeIInfLeISupTheory.step_bound_in_proof_s_sup_step hD h
theorem strict_mono_eq_step {x : L2Filtration L} (hx : (Set.range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  LeIInfLeISupTheory.strict_mono_eq_step hx
section shiftShiftIsCompl
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include hvImpl in
theorem bot_identity_comp_step : f ⊥ = ⊥ := CompleteRankLattice.a_eq_bot (by rw [hvImpl, CompleteRankLattice.val_bot])
theorem const_identity_l2_filtrations (c : ℝ) : mapRankPreserving f hvImpl ht (const c) = const c := by
  ext a; simp only [step_identity_l2_filtrations, const_eq_bot, apply_ite f, ht, bot_identity_comp_step f hvImpl]
theorem step_identity_apply_ite_eq (S : L) : mapRankPreserving f hvImpl ht (ofLatticeElement S) = ofLatticeElement (f S) := by
  ext a; simp only [step_identity_l2_filtrations, step_eq_bot_comp_step, apply_ite f, ht, bot_identity_comp_step f hvImpl]
theorem eval_iff_identity_comp_step (t : ℝ≥0) (x : L2Filtration L) : mapRankPreserving f hvImpl ht (dilate t x) = dilate t (mapRankPreserving f hvImpl ht x) := by
  ext a; simp only [step_identity_l2_filtrations, z_mod_eq_cone, const_eq_bot, apply_ite f, ht, bot_identity_comp_step f hvImpl]
theorem step_identity_apply_ite_eq_comp_step (A : ℝ≥0) (x : L2Filtration L) : mapRankPreserving f hvImpl ht (truncate A x) = truncate A (mapRankPreserving f hvImpl ht x) := by
  ext a; simp only [step_identity_l2_filtrations, step_identity, apply_ite f, ht, bot_identity_comp_step f hvImpl]
end shiftShiftIsCompl
end L2Filtration

end ArithmeticProofFramework
