-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace ValBotLintegralLiminfLeTheory
open RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

structure SublatticeBotMemTopMemIioData (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  existsIdealWellFoundedGt : ∀ T c, (∀ ε > 0, ∃ S ∈ P, rankDistance S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def IioCondition (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def matrixGtUpperBounds (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem IioCondition.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ} (h : a < a') {S S' : L}
    (hS : IioCondition P d a S) (hS' : IioCondition P d a' S') : S' ≤ S := by
  have h₁ := hS.2 _ (P.sup_mem hS'.1 hS.1)
  have h₂ := hS'.2 _ (P.inf_mem hS'.1 hS.1)
  have h₃ := sup _ hS'.1 _ hS.1
  have h₄ : val (S' ⊔ S) = val S' + val S - val (S' ⊓ S) := by linarith [val_sup_add_val_inf S' S]
  rw [h₄] at h₁
  refine a_le_b (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  rw [rel]
  linarith

private theorem a_nonpos_one_ne_zero {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  exact (h n).not_gt ((div_lt_iff₀ pos).1 hn)

namespace SublatticeBotMemTopMemIioData
variable (hd : SublatticeBotMemTopMemIioData P d)
include hd

theorem and_lim_mem {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => rankDistance (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.existsIdealWellFoundedGt T c fun ε hε => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ :=
    (hS.and ((lim.eventually_lt_const hε).and (hu.eventually_const_lt (sub_lt_self c hε)))).exists
  exact ⟨S i, h₁.1, h₂, h₃.trans_le h₁.2⟩

theorem bdd_above_gt_mul (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * totalRank L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h₁ : -a * val S ≤ |a| * val S := mul_le_mul_of_nonneg_right (neg_le_abs a) (CompleteRankLattice.padic_val_rat_nonneg S)
  have h₂ := mul_le_mul_of_nonneg_left (CompleteRankLattice.le_top_ord_nonneg_le S) (abs_nonneg a)
  have h₃ := hC S hS
  dsimp only
  linarith

theorem mul_bound_in_proof_iio_bot_mem (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ matrixGtUpperBounds P d a :=
  le_csSup (hd.bdd_above_gt_mul a) ⟨S, hS, rfl⟩

theorem gen_eq_aeval (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_lt_csSup (s := (fun S => d S - a * val S) '' P)
    ⟨_, ⊥, hd.bot_mem, rfl⟩ (sub_lt_self (matrixGtUpperBounds P d a) hε)
  exact ⟨S, hS, h⟩

theorem antitone_in_proof_iio_bot_mem : Antitone (matrixGtUpperBounds P d) := fun a b h =>
  csSup_le ⟨_, ⊥, hd.bot_mem, rfl⟩ <| by
    rintro _ ⟨S, hS, rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (CompleteRankLattice.padic_val_rat_nonneg S)) _).trans (hd.mul_bound_in_proof_iio_bot_mem a hS)

theorem valuation_eq_one_iio_bot_mem {a r : ℝ} (h : HasDerivAt (matrixGtUpperBounds P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  have small := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hη)
  obtain ⟨t₂, ht₂, ht⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨t, pos, lt⟩ : ∃ t > 0, t < t₂ := ⟨t₂ / 2, half_pos ht₂, half_lt_self ht₂⟩
  have up := ht (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos pos])
  have down := ht (y := -t) (by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos pos])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at up down
  rw [abs_of_pos pos] at up
  rw [abs_neg t, abs_of_pos pos] at down
  refine ⟨η / 2 * t, by positivity, fun S hS is_open_mem_target => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd.mul_bound_in_proof_iio_bot_mem (a + t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (matrixGtUpperBounds P d (a + t) - matrixGtUpperBounds P d a - t * -r)]
  · have := hd.mul_bound_in_proof_iio_bot_mem (a + -t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (matrixGtUpperBounds P d (a + -t) - matrixGtUpperBounds P d a - -t * -r)]

theorem mul_bound_in_proof_slope_maximisers {a : ℝ} (h : DifferentiableAt ℝ (matrixGtUpperBounds P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S → matrixGtUpperBounds P d a - ε < d T - a * val T →
      rankDistance S T < η := by
  obtain ⟨ε, hε, is_open_mem_target⟩ := hd.valuation_eq_one_iio_bot_mem (a := a) (r := -deriv (matrixGtUpperBounds P d) a) (by simpa using h.hasDerivAt)
    (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT h₁ h₂ => ?_⟩
  have h₃ := hd.sup S hS T hT
  have h₄ : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by rw [← mul_add, val_sup_add_val_inf, mul_add]
  have h₅ := hd.mul_bound_in_proof_iio_bot_mem a (P.sup_mem hS hT)
  have h₆ := hd.mul_bound_in_proof_iio_bot_mem a (P.inf_mem hS hT)
  have h₇ := abs_le.1 (is_open_mem_target _ (P.sup_mem hS hT) (by linarith))
  have h₈ := abs_le.1 (is_open_mem_target _ (P.inf_mem hS hT) (by linarith))
  rw [rankDistance]
  linarith [h₇.2, h₈.1]

theorem exists_one_div_pos_of_nat_tendsto_one_div_add {a : ℝ} (h : DifferentiableAt ℝ (matrixGtUpperBounds P d) a) : ∃ S, IioCondition P d a S := by
  choose S hS is_open_mem_target using fun n : ℕ => hd.gen_eq_aeval a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hTendstoGtSub := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨T, hT⟩ := exists_lim_sig S fun η hη => by
    obtain ⟨ε, hε, close⟩ := hd.mul_bound_in_proof_slope_maximisers h hη
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hTendstoGtSub.eventually_lt_const hε)
    exact ⟨k, fun m hm n hn => close _ (hS m) _ (hS n) (by linarith [is_open_mem_target m, hk m hm])
      (by linarith [is_open_mem_target n, hk n hn])⟩
  have hTendstoIdentityIioBotMem : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => sub_bound _ _) hT)
  have := hd.and_lim_mem (u := fun n : ℕ => matrixGtUpperBounds P d a - 1 / (n + 1) + a * val (S n))
    (.of_forall fun n => ⟨hS n, by linarith [is_open_mem_target n]⟩) hT ((hTendstoGtSub.const_sub _).add (hTendstoIdentityIioBotMem.const_mul a))
  exact ⟨T, this.1, fun U hU => by linarith [hd.mul_bound_in_proof_iio_bot_mem a hU, this.2]⟩

theorem dense_in_proof_iio_bot_mem : Dense {a | ∃ S, IioCondition P d a S} := by
  refine (Measure.dense_of_ae (μ := volume) ?_)
  filter_upwards [hd.antitone_in_proof_iio_bot_mem.neg.ae_differentiableAt] with a ha
  exact hd.exists_one_div_pos_of_nat_tendsto_one_div_add (differentiableAt_neg_iff.1 ha)

theorem iio_membership {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, IioCondition P d b (m b)) (a : ℝ) :
    IioCondition P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have anti : ∀ b ∈ G, ∀ c ∈ G, b ≤ c → m c ≤ m b := fun b hb c hc h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hm b hb).le hd.sup l (hm c hc)
  have ne : (𝓝[G ∩ Iio a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal ?_ isClosed_closure
      (show a ∈ closure (Iio a) by simp))
    rw [inter_comm]
    exact hG.open_subset_closure_inter isOpen_Iio
  have : Nonempty (G ∩ Iio a :) := (ne.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  have dir : Directed (· ≥ ·) fun b : (G ∩ Iio a :) => m b := fun b c =>
    ⟨max b c, anti _ b.2.1 _ (max b c).2.1 (le_max_left b c), anti _ c.2.1 _ (max b c).2.1 (le_max_right b c)⟩
  have ballContinuousAt := CompleteRankLattice.is_glb_gt dir
  rw [iInf_subtype''] at ballContinuousAt
  generalize hT : ⨅ b ∈ G ∩ Iio a, m b = T at ballContinuousAt ⊢
  have le : ∀ b ∈ G ∩ Iio a, T ≤ m b := fun b hb => hT ▸ iInf₂_le b hb
  have hTendstoIdentityIioBotMem : Tendsto (fun b => val (m b)) (𝓝[G ∩ Iio a] a) (𝓝 (val T)) := by
    refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b hb =>
      hc.trans_le (strict_monotone_le (le b hb)), fun c hc => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b.2.2)] with b' h₁ h₂
    exact (strict_monotone_le (anti _ b.2.1 _ h₁.1 (le_of_lt h₂))).trans_lt hb
  have hTendstoEqByIioBotMem : Tendsto (fun b => rankDistance (m b) T) (𝓝[G ∩ Iio a] a) (𝓝 0) := by
    refine (sub_self (val T) ▸ hTendstoIdentityIioBotMem.sub_const (val T)).congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
    exact (rank_distance_of_le (le b hb)).symm.trans (sup_comm_inf_comm_eq _ _)
  have hTendstoEqTendstoNhdsWithinOf : Tendsto (fun b => b) (𝓝[G ∩ Iio a] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ S ∈ P, T ∈ P ∧ d S - a * val S + a * val T ≤ d T := fun S hS =>
    hd.and_lim_mem (u := fun b => d S - b * val S + b * val (m b))
      (eventually_nhdsWithin_of_forall fun b (hb : b ∈ G ∩ Iio a) => ⟨(hm b hb.1).1, by linarith [(hm b hb.1).2 S hS]⟩) hTendstoEqByIioBotMem
      (((hTendstoEqTendstoNhdsWithinOf.mul_const _).const_sub _).add (hTendstoEqTendstoNhdsWithinOf.mul hTendstoIdentityIioBotMem))
  exact ⟨(key ⊥ hd.bot_mem).1, fun S hS => by linarith [(key S hS).2]⟩

theorem eval_eq_total_degree : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧ ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧
    ∀ a, IioCondition P d a (s a) := by
  have hG := hd.dense_in_proof_iio_bot_mem
  generalize hG' : {a | ∃ S, IioCondition P d a S} = G at hG
  have ex : ∀ a ∈ G, ∃ S, IioCondition P d a S := fun a ha => by rwa [← hG'] at ha
  choose! m hm using ex
  have max := hd.iio_membership hG hm
  have anti : Antitone fun a => ⨅ b ∈ G ∩ Iio a, m b := fun a a' h =>
    biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨_, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun c hc => ?_),
    CompleteRankLattice.a_eq_top ?_, CompleteRankLattice.a_eq_bot ?_, max⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between (show c < a from hc.2)
    exact iInf₂_le_of_le b hba (iInf₂_le c ⟨hc.1, hcb⟩)
  · refine sub_nonpos.1 (a_nonpos_one_ne_zero (C := C - d ⊤) fun n => ?_)
    have h₁ := (max (-n)).2 ⊤ hd.top_mem
    have h₂ := mul_le_mul_of_nonneg_left (strict_monotone_le (le_iSup (fun a => ⨅ b ∈ G ∩ Iio a, m b) (-n))) n.cast_nonneg
    rw [totalRank]
    linarith [hC _ (max (-n)).1]
  · refine a_nonpos_one_ne_zero (C := C) fun n => ?_
    have h₁ := (max n).2 ⊥ hd.bot_mem
    have h₂ := mul_le_mul_of_nonneg_left (strict_monotone_le (iInf_le (fun a => ⨅ b ∈ G ∩ Iio a, m b) n)) n.cast_nonneg
    rw [hd.bot, CompleteRankLattice.val_bot] at h₁
    linarith [hC _ (max n).1]

end SublatticeBotMemTopMemIioData
end ValBotLintegralLiminfLeTheory
end ArithmeticProofFramework
