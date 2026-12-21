-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.CompStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

theorem directed_ge_le_i_inf_le {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L} (hu : Antitone u)
    (hvImpl : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [CompleteRankLattice.sup_le_sup_left_sup_le_sup_right_eq hvImpl.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, CompleteRankLattice.sup_le_sup_left_sup_le_sup_right_eq hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (hvImpl (le_max_left c d)) (hu (le_max_right c d))

theorem sup_bound {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (directed_ge_le_i_inf_le (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h

structure CoeffCondition (x : L2Filtration L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem strict_mono_eq_univ {x : L2Filtration L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), CoeffCondition x β := by
  obtain ⟨n, β, strict, top, step⟩ := strict_mono_eq_step hx
  have none : ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi

theorem CoeffCondition.number_field_eq_one {x : L2Filtration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : CoeffCondition x β) : ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩

theorem CoeffCondition.step_eq_univ {x : L2Filtration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : CoeffCondition x β) (y : L2Filtration L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))

theorem iio_le_step (y : L2Filtration L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a + b, lt_sub_iff_add_lt.1 ha⟩ (by simp)

theorem step_identity_coeff_condition {x : L2Filtration L} (hx : (range x.step).Finite) (y : L2Filtration L) (c : ℝ) :
    (convolution x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := strict_mono_eq_univ hx
  rw [step_eq_iio_submodule_membership]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.step_eq_univ]
  have : Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (sup_bound (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (iio_le_step y c (β i))

theorem step_mem_s {S : Sublattice L} {x y : L2Filtration L} (hx : (range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (convolution x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := strict_mono_eq_univ hx
  obtain ⟨a, ha⟩ := h.number_field_eq_one
  rw [step_identity_coeff_condition hx, h.step_eq_univ]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)

theorem convolution_comm (x y : L2Filtration L) : convolution x y = convolution y x := by
  have mulMemOfReal : ∀ (x y : L2Filtration L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  ext c
  simp only [step_eq_iio_submodule_membership, (mulMemOfReal x y _).antisymm (mulMemOfReal y x _)]

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
