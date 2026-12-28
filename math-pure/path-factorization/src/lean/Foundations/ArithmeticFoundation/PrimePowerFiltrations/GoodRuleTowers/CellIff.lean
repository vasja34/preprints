-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.IsComplMem

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.ValBotCellTheory
variable {L : Type*} [CompleteRankLattice L]

theorem step_identity_cell_iff (x : L2Filtration L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem step_eq_ioi (x : L2Filtration L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem step_identity_good_rule_towers (x : L2Filtration L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem step_eq_bot_cell_iff (x : L2Filtration L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem step_eq_top_cell_iff (x : L2Filtration L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem step_mem_sublattice {K : Sublattice L} (closed : RealValuedLattice.rankClosure (K : Set L) ⊆ K) {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (comapBound : ∀ S ∈ K, L2Filtration.PairingsCancelAt x x' S) (a : ℝ) :
    x.step a ∈ sublatticeInProof K := by
  have dense : Dense {t | 0 < x.rankMeasure {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← step_identity_cell_iff x (fun n => (mem n).1) lim]
  refine sublattice_membership closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.rankMeasure {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.is_compl_linear_map null, fun S hS => (h.s_eq_step_shift_is_compl S).1 (comapBound S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : MeasurableSpaceMeasureFinCellData Ω L)

theorem cell_identity_cell_iff {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.cell_identity fun n => hE _, ← he.iInf_comp]

theorem value_eq_zero_cell_iff {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.hCellEqReal E hE, h, CompleteRankLattice.val_bot])

theorem cell_identity_measurable_set {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := value_eq_zero_cell_iff C (hE.inter hF) (by rw [C.hCellIdentity E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := value_eq_zero_cell_iff C (hE.union hF).compl (by
    have c := C.is_compl_cell (hE.union hF)
    rw [C.hCellIdentityComapSubmodule E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.cell_bound hF hE.compl ?_).antisymm (C.cell_bound hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem e_real_eq_step (x : L2Filtration L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E measurableGtENNReal cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (measurableGtENNReal q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← step_identity_good_rule_towers]
  simp only [← cell]
  rw [← cell_identity_cell_iff C fun q : {q : ℚ // (q : ℝ) < a} => measurableGtENNReal q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem submodule_eq_dep (x : L2Filtration L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, measurableGtENNReal, cell⟩ := e_real_eq_step C x hx
  have hMeasurableSetEqMeasurableSetLe : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const measurableGtENNReal
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    value_eq_zero_cell_iff C (.iInter fun n => hMeasurableSetEqMeasurableSetLe n) (by
      simp only [C.cell_identity fun n : ℕ => hMeasurableSetEqMeasurableSetLe n, cell, step_eq_bot_cell_iff])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    value_eq_zero_cell_iff C (MeasurableSet.iUnion fun n : ℕ => hMeasurableSetEqMeasurableSetLe (-n)).compl (by
      have c := C.is_compl_cell (MeasurableSet.iUnion fun n : ℕ => hMeasurableSetEqMeasurableSetLe (-n))
      simp only [C.cell_identity_good_rule_towers fun n : ℕ => hMeasurableSetEqMeasurableSetLe (-n), cell, step_eq_top_cell_iff] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, measurableGtENNReal.ereal_toReal, fun a => ?_⟩
  have hMeasurableSetEqMeasurableSetLeCellIff : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const measurableGtENNReal.ereal_toReal
  rw [← cell]
  refine (C.cell_bound hMeasurableSetEqMeasurableSetLeCellIff (hMeasurableSetEqMeasurableSetLe a) ?_).antisymm (C.cell_bound (hMeasurableSetEqMeasurableSetLe a) hMeasurableSetEqMeasurableSetLeCellIff ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem cell_eq_step {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (measurableGtENNReal : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hMeasurableSetEqMeasurableSetLe : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const measurableGtENNReal
  have compl := (h.symm.is_compl_mem_ioi a).symm
  rw [← step_eq_ioi x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.cell_identity_good_rule_towers hMeasurableSetEqMeasurableSetLe] at compl
  rw [← e, cell_identity_measurable_set C (.iUnion hMeasurableSetEqMeasurableSetLe) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem cell_iff {J : Type} {x x' : J → L2Filtration L} (h : L2Filtration.TopComapBoundConstData x x') :
    ∃ C : MeasurableSpaceMeasureFinCellData (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, L2Filtration.PairingsCancelAt (x j) (x' j) S) → C.MeasurableSetCellCondition S := by
  have weierstrassPIdentity := fun j => (h.top_in_proof j).sup_closed_inclusion
  let K : Sublattice L :=
    { carrier := {S | ∀ j, L2Filtration.PairingsCancelAt (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (weierstrassPIdentity j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (weierstrassPIdentity j).2.2.2.1 (hS j) (hT j) }
  have closed : RealValuedLattice.rankClosure (K : Set L) ⊆ K := fun S hS j =>
    (weierstrassPIdentity j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.comapBound i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.comapBound i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := sublattice_is_compl_mem (K := K) (fun j => (weierstrassPIdentity j).1) (fun j => (weierstrassPIdentity j).2.1) closed
  have step := fun j a => cells _ (step_mem_sublattice closed (h.top_in_proof j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have stepIdentityAntitoneConstImC := fun j a =>
    cells _ (step_mem_sublattice closed (h.top_in_proof j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f measurableGtENNReal cell using fun j => submodule_eq_dep C (x j) (step j)
  exact ⟨C.comapSubmodule (fun ω j => f j ω) (Measurable.of_eval measurableGtENNReal),
    fun j a => ⟨cell j a, cell_eq_step C (h.top_in_proof j) (stepIdentityAntitoneConstImC j) (measurableGtENNReal j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval measurableGtENNReal hE)⟩

end ArithmeticProofFramework.ValBotCellTheory
