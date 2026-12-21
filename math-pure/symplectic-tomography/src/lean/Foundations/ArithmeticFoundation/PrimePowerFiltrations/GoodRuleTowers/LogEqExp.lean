-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ValBotCellTheory
variable {B : Type*} [BooleanAlgebra B]

def OrderIdeal (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def logEqExp (b : B) : Set (OrderIdeal B) := {I | b ∉ I.1}

theorem top_eq_univ_log_eq_exp : logEqExp (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem bot_eq_empty_log_eq_exp : logEqExp (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem lower_subset {a b : B} (h : a ≤ b) : logEqExp a ⊆ logEqExp b := fun I ha hb => ha (I.1.lower h hb)

theorem union_identity_log_eq_exp (a b : B) : logEqExp (a ⊔ b) = logEqExp a ∪ logEqExp b := by
  ext I
  simp only [logEqExp, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem inter_identity_log_eq_exp (a b : B) : logEqExp (a ⊓ b) = logEqExp a ∩ logEqExp b :=
  (subset_inter (lower_subset inf_le_left) (lower_subset inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem is_compl_compl_eq_eq (a : B) : logEqExp aᶜ = (logEqExp a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (inter_identity_log_eq_exp _ _).symm.trans (by rw [inf_compl_eq_bot, bot_eq_empty_log_eq_exp, bot_eq_empty])
  · exact (union_identity_log_eq_exp _ _).symm.trans (by rw [sup_compl_eq_top, top_eq_univ_log_eq_exp, top_eq_univ])

theorem root_sdiff_eq_eq (a b : B) : logEqExp (a \ b) = logEqExp a \ logEqExp b := by
  rw [_root_.sdiff_eq, inter_identity_log_eq_exp, is_compl_compl_eq_eq, Set.sdiff_eq]

theorem exists_order_ideal {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ logEqExp (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem b_eq_bot {b : B} (h : logEqExp b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := exists_order_ideal (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem a_le_b_log_eq_exp {a b : B} (h : logEqExp a ⊆ logEqExp b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (b_eq_bot (by rw [root_sdiff_eq_eq, Set.sdiff_eq_empty.2 h]))

theorem injective_order_ideal : Function.Injective (logEqExp : B → Set (OrderIdeal B)) :=
  fun _ _ h => (a_le_b_log_eq_exp h.le).antisymm (a_le_b_log_eq_exp h.ge)

theorem is_set_ring_range : IsSetRing (range (logEqExp : B → Set (OrderIdeal B))) where
  empty_mem := ⟨⊥, bot_eq_empty_log_eq_exp⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, union_identity_log_eq_exp a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, root_sdiff_eq_eq a b⟩

instance : MeasurableSpace (OrderIdeal B) := .generateFrom (range logEqExp)

theorem measurable_set_in_proof_log_eq_exp (b : B) : MeasurableSet (logEqExp b) := .basic _ ⟨b, rfl⟩

theorem univ_eq_enn_real_integral_le_real (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (OrderIdeal B), ∀ b, ν (logEqExp b) = v b := by
  have inv : ∀ b : B, Function.invFun logEqExp (logEqExp b) = b := Function.leftInverse_invFun injective_order_ideal
  let m : AddContent ℝ≥0∞ (range (logEqExp : B → Set (OrderIdeal B))) :=
    is_set_ring_range.addContent_of_union (fun s => v (Function.invFun logEqExp s))
      (by rw [← bot_eq_empty_log_eq_exp, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← union_identity_log_eq_exp, inv, inv, inv]
        exact add a b (disjoint_iff.2 (b_eq_bot (by rw [inter_identity_log_eq_exp, h.inter_eq]))))
  have hm : ∀ b, m (logEqExp b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum is_set_ring_range fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero is_set_ring_range m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => logEqExp (b n) := funext fun n => (hb n).symm
      have hAddEqZero : Antitone b := fun i j h => a_le_b_log_eq_exp (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := exists_order_ideal hAddEqZero ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((hAddEqZero hk).trans_eq hn), bot]
  exact ⟨m.measure is_set_ring_range.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq is_set_ring_range.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [CompleteRankLattice L] (ι : BoundedLatticeHom B L)

theorem is_finite_measure_identity_log_eq_exp : ∃ ν : Measure (OrderIdeal B), IsFiniteMeasure ν ∧ ∀ b, ν.real (logEqExp b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := univ_eq_enn_real_integral_le_real (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, CompleteRankLattice.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := RealValuedLattice.val_sup_add_val_inf (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, CompleteRankLattice.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (CompleteRankLattice.padic_val_rat_nonneg _) (CompleteRankLattice.padic_val_rat_nonneg _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← top_eq_univ_log_eq_exp, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (CompleteRankLattice.padic_val_rat_nonneg _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (OrderIdeal B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (logEqExp b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem a_eq_b_log_eq_exp {a b : B} (h : logEqExp a =ᵐ[ν] logEqExp b) : a = b := by
  have le : ∀ {a b : B}, logEqExp a ≤ᵐ[ν] logEqExp b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((CompleteRankLattice.a_eq_bot ?_).trans ι.map_bot'.symm))
    rw [← hν, root_sdiff_eq_eq, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  apply le_antisymm
  · apply le
    filter_upwards [h] with _ he using he.mp
  · apply le
    filter_upwards [h] with _ he using he.mpr

theorem e_identity_log_eq_exp (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (OrderIdeal B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] logEqExp b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [bot_eq_empty_log_eq_exp]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [is_compl_compl_eq_eq]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, logEqExp (b n) = ⋃ n, logEqExp (partialSups b n) := by
      refine (iUnion_mono fun n => lower_subset (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => logEqExp (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, union_identity_log_eq_exp]
        exact union_subset ih (subset_iUnion (fun n => logEqExp (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => logEqExp (partialSups b n)) fun _ _ h => lower_subset (mono h))
    have lim' := CompleteRankLattice.tendsto_gt_at_top_congr (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => lower_subset (le n)) ?_
      (MeasurableSet.iUnion fun n => measurable_set_in_proof_log_eq_exp _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem cell_identity_log_eq_exp (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : MeasurableSpaceMeasureFinCellData (OrderIdeal B) L, (∀ b, C.cell (logEqExp b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := is_finite_measure_identity_log_eq_exp ι
  have rep : ∀ E : Set (OrderIdeal B), ∃ b, MeasurableSet E → E =ᵐ[ν] logEqExp b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (e_identity_log_eq_exp inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (OrderIdeal B)} {b : B}, MeasurableSet E → E =ᵐ[ν] logEqExp b → r E = b := fun hE h =>
    a_eq_b_log_eq_exp inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurable_set_in_proof_log_eq_exp b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq (b := ⊤) .univ (by rw [top_eq_univ_log_eq_exp]))).trans ι.map_top'
  · rw [uniq (hE.inter hF) (inter_identity_log_eq_exp (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (union_identity_log_eq_exp (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end ArithmeticProofFramework.ValBotCellTheory
