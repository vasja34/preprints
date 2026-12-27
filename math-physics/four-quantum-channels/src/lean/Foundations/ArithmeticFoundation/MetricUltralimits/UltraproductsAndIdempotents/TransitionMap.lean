-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.Ultralimit

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.LatticeInfCommTheory
open RealValuedLattice
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)]

def CondSuccCondition (a b : ∀ i, L i) : Prop := Tendsto (fun i => rankDistance (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem CondSuccCondition.lam_in_proof_left_mem_icc_dist_comm {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, rankDistance (a i) (b i) ≤ f i) :
    CondSuccCondition 𝒰 L a b := squeeze_zero (fun _ => rank_distance_nonneg ..) h hf

theorem CondSuccCondition.tendsto_const_nhds_congr {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : CondSuccCondition 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, value_eq_zero_directed_partial_sups])

theorem CondSuccCondition.symm {a b : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) : CondSuccCondition 𝒰 L b a := .lam_in_proof_left_mem_icc_dist_comm h fun _ => (sup_comm_inf_comm_eq ..).le

theorem CondSuccCondition.trans {a b c : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) (h' : CondSuccCondition 𝒰 L b c) : CondSuccCondition 𝒰 L a c :=
  .lam_in_proof_left_mem_icc_dist_comm (by simpa using Tendsto.add h h') fun i => rel_triangle _ (b i) _

theorem CondSuccCondition.submodule_eq_top {a a' b b' : ∀ i, L i} (h : CondSuccCondition 𝒰 L a a') (h' : CondSuccCondition 𝒰 L b b') : CondSuccCondition 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : CondSuccCondition 𝒰 L (a ⊔ b) (a' ⊔ b) := .lam_in_proof_left_mem_icc_dist_comm h fun _ => rel_identity_add_le_add_le_directed_partial_sups ..
  have h₂ : CondSuccCondition 𝒰 L (b ⊔ a') (b' ⊔ a') := .lam_in_proof_left_mem_icc_dist_comm h' fun _ => rel_identity_add_le_add_le_directed_partial_sups ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem CondSuccCondition.degree_of_le_n {a a' b b' : ∀ i, L i} (h : CondSuccCondition 𝒰 L a a') (h' : CondSuccCondition 𝒰 L b b') : CondSuccCondition 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : CondSuccCondition 𝒰 L (a ⊓ b) (a' ⊓ b) := .lam_in_proof_left_mem_icc_dist_comm h fun _ => rel_identity_add_le_add_le ..
  have h₂ : CondSuccCondition 𝒰 L (b ⊓ a') (b' ⊓ a') := .lam_in_proof_left_mem_icc_dist_comm h' fun _ => rel_identity_add_le_add_le ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def setoidTransitionMap : Setoid (∀ i, L i) := ⟨CondSuccCondition 𝒰 L, fun _ => .tendsto_const_nhds_congr (.of_forall fun _ => rfl), .symm, .trans⟩

def QuotientSetoidCarrier : Type u := Quotient (setoidTransitionMap 𝒰 L)

variable {L}

def QuotientSetoidCarrier.mk (a : ∀ i, L i) : QuotientSetoidCarrier 𝒰 L := Quotient.mk (setoidTransitionMap 𝒰 L) a

variable {𝒰}

theorem QuotientSetoidCarrier.surjective_in_proof_transition_map : Function.Surjective (QuotientSetoidCarrier.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem QuotientSetoidCarrier.finsupp_eq_s {a b : ∀ i, L i} : QuotientSetoidCarrier.mk 𝒰 a = QuotientSetoidCarrier.mk 𝒰 b ↔ CondSuccCondition 𝒰 L a b := Quotient.eq

instance : Max (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => CondSuccCondition.submodule_eq_top h h'⟩
instance : Min (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => CondSuccCondition.degree_of_le_n h h'⟩

theorem QuotientSetoidCarrier.strict_eq (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 a ⊔ QuotientSetoidCarrier.mk 𝒰 b := rfl
theorem QuotientSetoidCarrier.strict_eq_transition_map (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊓ b) = QuotientSetoidCarrier.mk 𝒰 a ⊓ QuotientSetoidCarrier.mk 𝒰 b := rfl

instance : Lattice (QuotientSetoidCarrier 𝒰 L) :=
  Lattice.mk'
    (QuotientSetoidCarrier.surjective_in_proof_transition_map.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_comm a b))
    (QuotientSetoidCarrier.surjective_in_proof_transition_map.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_assoc a b c))
    (QuotientSetoidCarrier.surjective_in_proof_transition_map.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_comm a b))
    (QuotientSetoidCarrier.surjective_in_proof_transition_map.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_assoc a b c))
    (QuotientSetoidCarrier.surjective_in_proof_transition_map.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) sup_inf_self)
    (QuotientSetoidCarrier.surjective_in_proof_transition_map.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def QuotientSetoidCarrier.idealInclusion : LatticeHom (∀ i, L i) (QuotientSetoidCarrier 𝒰 L) := ⟨⟨QuotientSetoidCarrier.mk 𝒰, QuotientSetoidCarrier.strict_eq⟩, QuotientSetoidCarrier.strict_eq_transition_map⟩

theorem QuotientSetoidCarrier.monotone_in_proof_transition_map : Monotone (QuotientSetoidCarrier.mk 𝒰 (L := L)) := OrderHomClass.mono (QuotientSetoidCarrier.idealInclusion 𝒰 L)

theorem QuotientSetoidCarrier.sup_eq_right_mono_le {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    QuotientSetoidCarrier.mk 𝒰 a ≤ QuotientSetoidCarrier.mk 𝒰 b :=
  sup_eq_right.1 (QuotientSetoidCarrier.finsupp_eq_s.2 (.tendsto_const_nhds_congr (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (QuotientSetoidCarrier 𝒰 L) where
  top := QuotientSetoidCarrier.mk 𝒰 ⊤
  le_top := QuotientSetoidCarrier.surjective_in_proof_transition_map.forall.2 fun _ => QuotientSetoidCarrier.monotone_in_proof_transition_map le_top
  bot := QuotientSetoidCarrier.mk 𝒰 ⊥
  bot_le := QuotientSetoidCarrier.surjective_in_proof_transition_map.forall.2 fun _ => QuotientSetoidCarrier.monotone_in_proof_transition_map bot_le

theorem filter_le_add_transition_map {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := exists_filter_ultralimit 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteRankLattice.is_lub_gt mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (strict_monotone_le (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem filter_bound {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := exists_filter_ultralimit 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteRankLattice.is_glb_gt anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (strict_monotone_le (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem QuotientSetoidCarrier.monotone_identity_transition_map {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjective_in_proof_transition_map (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, QuotientSetoidCarrier.strict_eq, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem QuotientSetoidCarrier.antitone_identity {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjective_in_proof_transition_map (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [QuotientSetoidCarrier.strict_eq_transition_map, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C)
include hC

theorem tendsto_gt_transition_map (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (ultralimit 𝒰 fun i => val (a i))) :=
  tendsto_tendsto_gt 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (CompleteRankLattice.padic_val_rat_nonneg _)).trans_le ((CompleteRankLattice.le_top_ord_nonneg_le _).trans hi))

theorem CondSuccCondition.sub_eq_zero_abs_nonpos_iff_gt {a b : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) :
    (ultralimit 𝒰 fun i => val (a i)) = ultralimit 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendsto_gt_transition_map hC a).sub (tendsto_gt_transition_map hC b)).abs h fun _ => sub_bound ..

def QuotientSetoidCarrier.val : QuotientSetoidCarrier 𝒰 L → ℝ := Quotient.lift (fun a => ultralimit 𝒰 fun i => ArithmeticProofFramework.val (a i)) fun _ _ h => CondSuccCondition.sub_eq_zero_abs_nonpos_iff_gt hC h

theorem QuotientSetoidCarrier.tendsto_gt_at_top_tendsto (a : ∀ i, L i) : Tendsto (fun i => ArithmeticProofFramework.val (a i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
  tendsto_gt_transition_map hC a

theorem QuotientSetoidCarrier.c_ne_pow (A B : QuotientSetoidCarrier 𝒰 L) : QuotientSetoidCarrier.val hC (A ⊔ B) + QuotientSetoidCarrier.val hC (A ⊓ B) = QuotientSetoidCarrier.val hC A + QuotientSetoidCarrier.val hC B := by
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjective_in_proof_transition_map A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjective_in_proof_transition_map B
  exact tendsto_nhds_unique ((QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC (a ⊔ b)).add (QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC (a ⊓ b)))
    (((QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC a).add (QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC b)).congr fun i => (RealValuedLattice.val_sup_add_val_inf (a i) (b i)).symm)

theorem QuotientSetoidCarrier.strict : StrictMono (QuotientSetoidCarrier.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjective_in_proof_transition_map A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjective_in_proof_transition_map B
  have hb : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => rankDistance (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a ⊔ b)) - QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
    ((QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC (a ⊔ b)).sub (QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC a)).congr fun i => (rank_distance_of_le le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => rank_distance_nonneg ..).lt_of_ne fun h => hAB.ne (QuotientSetoidCarrier.finsupp_eq_s.2 ?_))
  rwa [← h] at hd

theorem QuotientSetoidCarrier.up (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientSetoidCarrier.monotone_identity_transition_map hA
  obtain rfl : A = fun n => QuotientSetoidCarrier.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hvImpl⟩ := filter_le_add_transition_map ha (fun n => QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC (a n)) (le_ciSup hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) ≤ QuotientSetoidCarrier.mk 𝒰 b := fun n => QuotientSetoidCarrier.sup_eq_right_mono_le (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 b) = ⨆ n, QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((QuotientSetoidCarrier.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC b) (hvImpl k)).trans (add_le_add_right hk.le _)

theorem QuotientSetoidCarrier.transition_map_impl (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientSetoidCarrier.antitone_identity hA
  obtain rfl : A = fun n => QuotientSetoidCarrier.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hvImpl⟩ := filter_bound ha (fun n => QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC (a n)) (ciInf_le hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 b ≤ QuotientSetoidCarrier.mk 𝒰 (a n) := fun n => QuotientSetoidCarrier.sup_eq_right_mono_le (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 b) = ⨅ n, QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((QuotientSetoidCarrier.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (QuotientSetoidCarrier.tendsto_gt_at_top_tendsto hC b) (hvImpl k))

@[reducible] def QuotientSetoidCarrier.subTransitionMap : RealValuedLattice (QuotientSetoidCarrier 𝒰 L) where
  val := QuotientSetoidCarrier.val hC
  val_sup_add_val_inf := QuotientSetoidCarrier.c_ne_pow hC
  strict := QuotientSetoidCarrier.strict hC
  up := QuotientSetoidCarrier.up hC
  down := QuotientSetoidCarrier.transition_map_impl hC

theorem QuotientSetoidCarrier.val_in_proof_transition_map : QuotientSetoidCarrier.val hC ⊥ = 0 :=
  sub_eq_zero_abs_nonpos_iff_gt (tendsto_const_nhds.congr fun _ => CompleteRankLattice.val_bot.symm)

@[reducible] def QuotientSetoidCarrier.strictInProof : CompleteRankLattice (QuotientSetoidCarrier 𝒰 L) := @CompleteRankLattice.sSupSInf _ _ _ (QuotientSetoidCarrier.subTransitionMap hC) (QuotientSetoidCarrier.val_in_proof_transition_map hC)

end ArithmeticProofFramework.LatticeInfCommTheory
