-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.AlgebraMapSubmodules

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
variable {N : LatticeSystem.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure AntiAntitoneAntitoneConstData where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shiftInProof N q ι ≤ a q

namespace AntiAntitoneAntitoneConstData
variable (A B : AntiAntitoneAntitoneConstData N ι) (C : AntiAntitoneAntitoneConstData N κ)

theorem anti_trans_le_gt : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => (A.a q).1 := ⟨A.anti, fun q => (dep_condition_eq q).trans_le (A.ge q)⟩

def antiSupLeSup (a : ℕ → N.L ι) (h : Antitone a) : AntiAntitoneAntitoneConstData N ι where
  a q := a q ⊔ shiftInProof N q ι
  anti _ _ hq := sup_le_sup (h hq) (antitone_gt (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def numberFieldEqOne : AntiAntitoneAntitoneConstData N ι := ⟨fun q => shiftInProof N q ι, fun _ _ hq => antitone_gt (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def supLeSupRightAnti (D : N.L ι) : AntiAntitoneAntitoneConstData N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def memAnti {s : ℕ → N.toSubmoduleSystem.Sub ι} (hs : SubAntiAntitoneTowData (algebraMapIdentity N) s) (mem : ∀ q, s q ∈ N.L ι) : AntiAntitoneAntitoneConstData N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((dep_condition_eq q).ge.trans (hs.ge q))⟩

theorem sup_le_sup_anti_gt (t : Matrix κ ι ℤ) : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ hq => sup_le_sup (mono_identity t (A.anti_trans_le_gt.anti hq)) (C.anti_trans_le_gt.anti hq),
    fun q => (C.anti_trans_le_gt.ge q).trans le_sup_right⟩

def memAntiMatrix (t : Matrix κ ι ℤ) : AntiAntitoneAntitoneConstData N κ :=
  memAnti (A.sup_le_sup_anti_gt C t) fun q => N.map_sup_mem t _ (A.a q).2 _ (C.a q).2

def elimFromRows (t : Matrix κ ι ℤ) : AntiAntitoneAntitoneConstData N ι :=
  memAnti (A.anti_trans_le_gt.degree_of_le_n (C.anti_trans_le_gt.comap_submodule t)) fun q => N.inf_comap_mem t _ (A.a q).2 _ (C.a q).2

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N))

def mvPolynomialIffHyperfilter : r.N.toSubmoduleSystem.Sub ι := r.lim fun q => (A.a q).1

theorem lim_identity_antitone_const_im_c (a : ℕ → N.L ι) (h : Antitone a) : (antiSupLeSup a h).mvPolynomialIffHyperfilter r = r.lim fun q => (a q).1 := by
  rw [← r.lim_identity_antitone_lim antitone_in_proof_algebra_map_submodules (A := fun q => (a q).1) h]
  simp only [dep_condition_eq]
  rfl

theorem bot_identity_antitone_const_im_c : (numberFieldEqOne : AntiAntitoneAntitoneConstData N ι).mvPolynomialIffHyperfilter r = ⊥ := by
  rw [← r.bot, ← r.lim_identity_antitone_lim antitone_in_proof_algebra_map_submodules antitone_const]
  simp only [dep_condition_eq, bot_sup_eq]
  rfl

theorem sup_identity_identity_antitone_const_im_c (D : N.L ι) : (A.supLeSupRightAnti D).mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r ⊔ supIdentity r D.1 := r.sup A.anti_trans_le_gt.anti antitone_const

theorem anti_sup_eq (t : Matrix κ ι ℤ) : (A.memAntiMatrix C t).mvPolynomialIffHyperfilter r = (A.mvPolynomialIffHyperfilter r).map t ⊔ C.mvPolynomialIffHyperfilter r := by
  rw [mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, ← r.map t A.anti_trans_le_gt.anti]
  exact r.sup (fun _ _ hq => mono_identity t (A.anti_trans_le_gt.anti hq)) C.anti_trans_le_gt.anti

theorem comap_submodule_identity_antitone_const_im_c (t : Matrix κ ι ℤ) : (A.elimFromRows C t).mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r ⊓ (C.mvPolynomialIffHyperfilter r).comap t := by
  rw [mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, ← r.comap t C.anti_trans_le_gt]
  exact r.inf A.anti_trans_le_gt (C.anti_trans_le_gt.comap_submodule t)

theorem antitone_gt_shift (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def subAntitoneConstImC (s : ℝ) : r.N.toSubmoduleSystem.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem lim_bound_anti_le (s : ℝ) (h : A.mvPolynomialIffHyperfilter r ≤ B.mvPolynomialIffHyperfilter r) : A.subAntitoneConstImC r s ≤ B.subAntitoneConstImC r s := by
  refine r.lim_bound (A.antitone_gt_shift s) (B.antitone_gt_shift s) fun q => ?_
  refine MeasuredSubmoduleSystem.CondSuccCondition.tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm (r.tendsto_gt_rel_antitone_lim A.anti_trans_le_gt.anti B.anti_trans_le_gt.anti h q) (.of_forall fun q' => ?_)
  rw [B.anti_trans_le_gt.lim_identity_antitone_lim, ← N.rel_shift_shift s]
  exact N.rel_bound _ le_sup_left

theorem prime_le_icc (D : N.L ι) : ∃ b ∈ N.L ι, supIdentity r b = A.mvPolynomialIffHyperfilter r ⊔ supIdentity r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := valuation_subring_eq_s (fun q => ((A.supLeSupRightAnti D).a q).2) (A.supLeSupRightAnti D).anti_trans_le_gt.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← sup_identity_identity_antitone_const_im_c]
  exact le_antisymm (r.mono antitone_const (A.supLeSupRightAnti D).anti_trans_le_gt.anti le)
    (r.lim_bound (A.supLeSupRightAnti D).anti_trans_le_gt.anti antitone_const fun q =>
      MeasuredSubmoduleSystem.CondSuccCondition.tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm lim (.of_forall fun _ => N.rel_bound _ le_sup_left))

theorem rel_identity_antitone_const_im_c : r.N.rel (A.mvPolynomialIffHyperfilter r) (B.mvPolynomialIffHyperfilter r) = ⨆ φ : ℕ, r.N.rel (A.mvPolynomialIffHyperfilter r) (B.mvPolynomialIffHyperfilter r ⊔ supIdentity r (N.subShiftPreorder φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.rel_bound _ le_sup_left)
  rw [mvPolynomialIffHyperfilter, mvPolynomialIffHyperfilter, r.rel A.anti_trans_le_gt.anti B.anti_trans_le_gt.anti]
  refine iSup_mono fun q => ?_
  rw [supIdentity, ← r.sup B.anti_trans_le_gt.anti antitone_const,
    r.rel A.anti_trans_le_gt.anti fun _ _ h => sup_le_sup_right (B.anti_trans_le_gt.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.rel_bound _ ?_)
  simp only [dep_condition_eq, sup_assoc, sup_idem, le_refl]
end AntiAntitoneAntitoneConstData

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N))

theorem sup_closed_gt : SupClosed (Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.memAntiMatrix B 1, by simp only [AntiAntitoneAntitoneConstData.anti_sup_eq, Sub.matrix_eq_s]⟩

theorem inf_closed_gt : InfClosed (Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.elimFromRows B 1, by simp only [AntiAntitoneAntitoneConstData.comap_submodule_identity_antitone_const_im_c, comap_one]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleSystem.Sub ι) :=
  ⟨Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r, sup_closed_gt r, inf_closed_gt r⟩

theorem im_c_membership (t : Matrix κ ι ℤ) {S : r.N.toSubmoduleSystem.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.memAntiMatrix .numberFieldEqOne t, by simp only [AntiAntitoneAntitoneConstData.anti_sup_eq, AntiAntitoneAntitoneConstData.bot_identity_antitone_const_im_c, sup_bot_eq]⟩

open Classical in
def finrankEqSubmodule (t : ℝ) (S : r.N.toSubmoduleSystem.Sub ι) : r.N.toSubmoduleSystem.Sub ι :=
  if h : ∃ A : AntiAntitoneAntitoneConstData N ι, A.mvPolynomialIffHyperfilter r = S then h.choose.subAntitoneConstImC r (-t) else S

theorem dite_eq_left_le_antisymm_eq (t : ℝ) (A : AntiAntitoneAntitoneConstData N ι) : finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r) = A.subAntitoneConstImC r (-t) := by
  have h : ∃ B : AntiAntitoneAntitoneConstData N ι, B.mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r := ⟨A, rfl⟩
  rw [finrankEqSubmodule, dite_eq_left h]
  exact le_antisymm (AntiAntitoneAntitoneConstData.lim_bound_anti_le r _ h.choose_spec.le) (AntiAntitoneAntitoneConstData.lim_bound_anti_le r _ h.choose_spec.ge)

theorem sup_identity_identity_tagged_functional_realization (t : ℝ) (A : N.L ι) : finrankEqSubmodule r t (supIdentity r A.1) = supIdentity r (N.shift (-t) ι A).1 := by
  let B : AntiAntitoneAntitoneConstData N ι := .antiSupLeSup (fun _ => A) antitone_const
  rw [show supIdentity r A.1 = B.mvPolynomialIffHyperfilter r from (AntiAntitoneAntitoneConstData.lim_identity_antitone_const_im_c r _ _).symm, dite_eq_left_le_antisymm_eq]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.subShiftPreorder (q - -t) ι :=
    fun q => shift_identity_unit_translation _ _ A
  refine le_antisymm (r.lim_bound_antitone_lim (B.antitone_gt_shift _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.antitone_gt_shift _) fun q => le_sup_left.trans (e q).ge)
  rw [e, dep_condition_eq]
  refine sup_le_sup_left (antitone_gt ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem app_identity_sub_eq_app (φ : ℝ) : finrankEqSubmodule r φ ((supIdentity r N.o).pow ι) = supIdentity r (N.subShiftPreorder φ ι) := by
  rw [← sup_identity_identity_unit]
  exact sup_identity_identity_tagged_functional_realization r φ ⟨_, N.pow_mem ι⟩

theorem sup_identity_identity (t φ : ℝ) (A : AntiAntitoneAntitoneConstData N ι) :
    finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r) ⊔ supIdentity r (N.subShiftPreorder φ ι) = finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r ⊔ supIdentity r (N.subShiftPreorder (φ - t) ι)) := by
  rw [← shift_identity_tagged_functional_realization (φ - t), ← AntiAntitoneAntitoneConstData.sup_identity_identity_antitone_const_im_c, dite_eq_left_le_antisymm_eq, dite_eq_left_le_antisymm_eq, AntiAntitoneAntitoneConstData.subAntitoneConstImC, AntiAntitoneAntitoneConstData.subAntitoneConstImC, supIdentity,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.antitone_gt_shift _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.supLeSupRightAnti (shiftInProof N (φ - t) ι)).a q = A.a q ⊔ shiftInProof N (φ - t) ι from rfl, shift_identity_unit_translation,
    show φ - t - -t = φ by ring]

variable (h : N.LamInProof)
include h

theorem valued_le_multiplicative (S : ℕ → r.N.toSubmoduleSystem.Sub ι) (hS : ∀ n, S n ∈ sublatticeSubAlgebraMapSubmodules r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ supIdentity r (N.subShiftPreorder n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ supIdentity r (N.subShiftPreorder n ι) = S n := by
  choose a ha e using hS
  have stepIdentityAntitoneConstImC : ∀ n, a n = a (n + 1) ⊔ N.subShiftPreorder n ι := fun n => by
    have e' : supIdentity r (a n) = supIdentity r (a (n + 1) ⊔ N.subShiftPreorder n ι) := by rw [sup_identity_identity_sup_closed, e, e, ← step]
    exact le_antisymm
      ((sup_identity_iff_algebra_map_submodules r (tails_tendsto_nat_cast_at_top_at_top h ((N.L ι).supClosed (ha _) (shift_mem _)))).1 e'.le)
      ((sup_identity_iff_algebra_map_submodules r (tails_tendsto_nat_cast_at_top_at_top h (ha n))).1 e'.ge)
  have tow : SubAntiAntitoneTowData (algebraMapIdentity N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (stepIdentityAntitoneConstImC q).ge,
    fun q => (dep_condition_eq q).le.trans (le_sup_right.trans (stepIdentityAntitoneConstImC q).ge)⟩
  let A : AntiAntitoneAntitoneConstData N ι := .memAnti tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← shift_identity_tagged_functional_realization, ← AntiAntitoneAntitoneConstData.sup_identity_identity_antitone_const_im_c, ← e]
  refine r.lim_identity_tagged_functional_realization (A.supLeSupRightAnti _).anti_trans_le_gt.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.subShiftPreorder n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((dep_condition_eq n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, stepIdentityAntitoneConstImC q, sup_assoc, sup_eq_right.2 (antitone_gt (Nat.cast_le.2 hq))]

def nontrivialTensorProduct : ClosedSubmoduleSystem where
  toLatticeSystem := norm r h
  C ι _ := imC r ι
  L_le_C ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.antiSupLeSup (fun _ => ⟨A, hA⟩) antitone_const, AntiAntitoneAntitoneConstData.lim_identity_antitone_const_im_c r _ _⟩
  bot_mem' ι _ := ⟨.numberFieldEqOne, AntiAntitoneAntitoneConstData.bot_identity_antitone_const_im_c r⟩
  map_mem_C t _ := im_c_membership r t
  inf_comap_mem_C t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.elimFromRows B t, A.comap_submodule_identity_antitone_const_im_c B r t⟩
  directSum_mem_C S hS T hT := by
    classical
    rw [direct_sum_submodules_eq_matrix]
    exact (imC r _).supClosed (im_c_membership r _ hS) (im_c_membership r _ hT)
  scale t _ _ := finrankEqSubmodule r t
  scale_mem_C t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.antiSupLeSup _ (A.antitone_gt_shift (-t)), (AntiAntitoneAntitoneConstData.lim_identity_antitone_const_im_c r _ _).trans (dite_eq_left_le_antisymm_eq r t A).symm⟩
  scale_eq_shift_neg t ι _ S := by
    obtain ⟨A, rfl⟩ := (sublatticeSubSymm r h ι).surjective S
    exact (sup_identity_identity_tagged_functional_realization r t A).trans (sublattice_sub_eq_sup_identity r h (-t) A rfl).symm
  scale_le t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (dite_eq_left_le_antisymm_eq r t A).trans_le (r.mono (A.antitone_gt_shift _) A.anti_trans_le_gt.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, shift_eq_a] at this
  scale_sup_scale t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (app_identity_sub_eq_app r φ)).trans ((sup_identity_identity r t φ A).trans (congrArg (fun X => finrankEqSubmodule r t (_ ⊔ X)) (app_identity_sub_eq_app r _).symm))
  sup_scale_mem_L φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.prime_le_icc r (shiftInProof N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (app_identity_sub_eq_app r φ).symm)⟩
  rel_eq_iSup_rel_sup_scale := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.rel_identity_antitone_const_im_c B r).trans (iSup_congr fun φ => ?_)
    rw [← app_identity_sub_eq_app, ← r.N.rel_identity, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := valued_le_multiplicative r h S hS fun n => (step n).trans (congrArg _ (app_identity_sub_eq_app r n))
    exact ⟨T, hT, fun n => (congrArg _ (app_identity_sub_eq_app r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← rel_identity_algebra_map_submodules r A (tails_tendsto_nat_cast_at_top_at_top h (shift_mem _)), ← rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h hA), ← app_identity_sub_eq_app, ← app_identity_sub_eq_app]
    rfl

end ArithmeticProofFramework.DepCondition
