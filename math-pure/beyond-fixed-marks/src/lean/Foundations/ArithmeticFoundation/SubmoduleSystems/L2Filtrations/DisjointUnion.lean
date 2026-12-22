-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AevalEqRange

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {ι : Type*} [DecidableEq ι]

def FilterConditionDisjointUnion (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem FilterConditionDisjointUnion.disjoint_union_impl {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : FilterConditionDisjointUnion g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.finite_toSet.image f).bddBelow
  have e : (P.filter fun i => c ≤ f i) = P := Finset.filter_true_of_mem fun i hi => hc (mem_image_of_mem f hi)
  simpa only [e] using h c

theorem FilterConditionDisjointUnion.insert_update {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : FilterConditionDisjointUnion g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    FilterConditionDisjointUnion g f (insert a P) (Function.update m a (g (insert a P) - g P)) := fun c => by
  have toLexIdentity : ∀ D ⊆ P, ∑ i ∈ D, Function.update m a (g (Insert.insert a P) - g P) i = ∑ i ∈ D, m i :=
    fun D hD => Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hD hi) ha) _ _
  rw [Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.filter_true_of_mem fun i hi => hc.trans (least i hi), Finset.sum_insert ha, toLexIdentity P subset_rfl,
      Function.update_self, ← h.disjoint_union_impl, sub_add_cancel]
  · rw [toLexIdentity _ (Finset.filter_subset _ _), h c]

theorem log_pos_disjoint_union {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) : ∃ m, FilterConditionDisjointUnion g f P m := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0⟩
  | insert a P ha least ih => exact ih.elim fun m hm => ⟨_, hm.insert_update ha least⟩

theorem sum_bound_disjoint_union [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, FilterConditionDisjointUnion g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0, fun D hD _ => by simp [Finset.subset_empty.1 hD, h0]⟩
  | insert a P ha least ih =>
    have up : IsUpperSet (P : Set ι) := fun i j hij hi => by
      refine (Finset.mem_insert.1 (hP hij (Finset.mem_insert_of_mem hi))).resolve_left fun e => ?_
      subst e
      exact (hf (hij.lt_of_ne fun e => ha (e ▸ hi))).not_ge (least i hi)
    obtain ⟨m, hm, le⟩ := ih up
    refine ⟨_, hm.insert_update ha least, fun D hD hD' => ?_⟩
    have toLexIdentity : ∑ i ∈ D ∩ P, Function.update m a (g (insert a P) - g P) i = ∑ i ∈ D ∩ P, m i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_inter.1 hi).2 ha) _ _
    have low := le (D ∩ P) Finset.inter_subset_right (Finset.coe_inter D P ▸ hD'.inter up)
    by_cases hPowBoundDisjointUnion : a ∈ D
    · have union : D ∪ P = insert a P := (Finset.union_subset hD (Finset.subset_insert a P)).antisymm
        (Finset.insert_subset (Finset.mem_union_left P hPowBoundDisjointUnion) Finset.subset_union_right)
      have inter : insert a (D ∩ P) = D := by rw [← Finset.inter_insert_of_mem hPowBoundDisjointUnion, Finset.inter_eq_left.2 hD]
      have step := sup D P hD' up
      have sum := Finset.sum_insert (s := D ∩ P) (a := a) (f := Function.update m a (g (insert a P) - g P))
        (by simp [ha])
      rw [union] at step
      rw [inter, toLexIdentity, Function.update_self] at sum
      linarith
    · have inter : D ∩ P = D := Finset.inter_eq_left.2 ((Finset.subset_insert_iff_of_notMem hPowBoundDisjointUnion).1 hD)
      rwa [← toLexIdentity, inter] at low

variable [Fintype ι]

def univFilterDisjointUnion (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem univ_filter_eq_sum_disjoint_union (m f : ι → ℝ) : univFilterDisjointUnion (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * aevalEqRange (f i) a := by
  funext a
  simp only [univFilterDisjointUnion, aevalEqRange, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem integrable_gt_sum (m f : ι → ℝ) : Integrable (univFilterDisjointUnion (fun D => ∑ i ∈ D, m i) f) := by
  rw [univ_filter_eq_sum_disjoint_union]
  exact integrable_finsetSum _ fun i _ => (integrable_gt_volume _).const_mul _

omit [DecidableEq ι] in
theorem univ_filter_eq_sum (m f : ι → ℝ) : ∫ a, univFilterDisjointUnion (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  rw [univ_filter_eq_sum_disjoint_union, integral_finsetSum _ fun i _ => (integrable_gt_volume _).const_mul _]
  simp only [integral_const_mul, ioi_eq_pow]

omit [DecidableEq ι] in
theorem FilterConditionDisjointUnion.univ_filter_identity_disjoint_union {g : Finset ι → ℝ} {f m : ι → ℝ} (h : FilterConditionDisjointUnion g f Finset.univ m) :
    univFilterDisjointUnion g f = univFilterDisjointUnion (fun D => ∑ i ∈ D, m i) f := by
  funext a
  rw [univFilterDisjointUnion, univFilterDisjointUnion, h a, h.disjoint_union_impl]

theorem integrable_univ_filter {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (univFilterDisjointUnion g f) := by
  obtain ⟨m, hm⟩ := log_pos_disjoint_union h0 f Finset.univ
  rw [hm.univ_filter_identity_disjoint_union]
  exact integrable_gt_sum m f

theorem univ_filter_bound [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f') (strict : StrictMono fun i => f i + f' i) :
    (∫ a, univFilterDisjointUnion g f a) + ∫ a, univFilterDisjointUnion g f' a ≤ ∫ a, univFilterDisjointUnion g (fun i => f i + f' i) a := by
  obtain ⟨m, hm, le⟩ := sum_bound_disjoint_union h0 sup strict Finset.univ (by simpa using isUpperSet_univ)
  have bound : ∀ u : ι → ℝ, Monotone u → ∫ a, univFilterDisjointUnion g u a ≤ ∑ i, m i * u i := fun u hu => by
    rw [← univ_filter_eq_sum]
    refine integral_mono (integrable_univ_filter h0 u) (integrable_gt_sum m u) fun a => ?_
    rw [univFilterDisjointUnion, univFilterDisjointUnion, hm.disjoint_union_impl]
    refine sub_le_sub_right (le _ (Finset.subset_univ _) fun i j hij hi => ?_) _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact hi.trans (hu hij)
  rw [hm.univ_filter_identity_disjoint_union, univ_filter_eq_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (bound f hf) (bound f' hf')

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
