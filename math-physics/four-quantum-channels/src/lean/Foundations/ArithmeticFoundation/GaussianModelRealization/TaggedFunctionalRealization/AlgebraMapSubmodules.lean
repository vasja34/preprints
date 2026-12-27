-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.AntitoneLim
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.UnitTranslation

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {N : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def algebraMapIdentity (q : ℕ) : N.toSubmoduleSystem.Sub Unit := N.subShiftPreorder q Unit

theorem antitone_in_proof_algebra_map_submodules : Antitone (algebraMapIdentity N) := fun _ _ h => antitone_gt (Nat.cast_le.2 h)

@[simp] theorem dep_condition_eq (q : ℕ) : (algebraMapIdentity N q).pow ι = N.subShiftPreorder q ι := le_antisymm_univ_identity_eq q

def LimTendstoAtTopAntiData (B : N.toSubmoduleSystem.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.subShiftPreorder q ι) B) atTop (𝓝 0)

theorem tails_tendsto_nat_cast_at_top_at_top (h : N.LamInProof) {B : N.toSubmoduleSystem.Sub ι} (hB : B ∈ N.L ι) : LimTendstoAtTopAntiData B :=
  MeasuredSubmoduleSystem.CondSuccCondition.tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (.of_forall fun _ => le_add_self)

theorem LimTendstoAtTopAntiData.comap_submodule {B : N.toSubmoduleSystem.Sub κ} (hB : LimTendstoAtTopAntiData B) (t : Matrix κ ι R) : LimTendstoAtTopAntiData (B.comap t) :=
  MeasuredSubmoduleSystem.CondSuccCondition.tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm hB (.of_forall fun q => by
    rw [← N.rel_map_comap]
    exact N.rel_bound_enn_real (shift_identity_sup_eq_right_le t q) B)

theorem LimTendstoAtTopAntiData.is_open_mem_target {B : N.toSubmoduleSystem.Sub ι} (hB : LimTendstoAtTopAntiData B) : N.CondSuccCondition atTop (fun q : ℕ => B ⊔ N.subShiftPreorder q ι) fun _ => B :=
  (MeasuredSubmoduleSystem.CondSuccCondition.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun _ => le_rfl)).deg_bound_in_proof hB

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N)) {A B : N.toSubmoduleSystem.Sub ι} {C : N.toSubmoduleSystem.Sub κ}

def supIdentity (A : N.toSubmoduleSystem.Sub ι) : r.N.toSubmoduleSystem.Sub ι := r.lim fun _ => A

theorem sup_identity_eq_bot : supIdentity r (⊥ : N.toSubmoduleSystem.Sub ι) = ⊥ := r.bot ι

theorem sup_identity_identity_sup_closed (A B : N.toSubmoduleSystem.Sub ι) : supIdentity r (A ⊔ B) = supIdentity r A ⊔ supIdentity r B := r.sup antitone_const antitone_const

theorem sup_identity_identity_to_submodule_system (t : Matrix κ ι R) (A : N.toSubmoduleSystem.Sub ι) : supIdentity r (A.map t) = (supIdentity r A).map t := r.map t antitone_const

theorem sup_identity_bound (h : A ≤ B) : supIdentity r A ≤ supIdentity r B := r.mono antitone_const antitone_const fun _ => h

theorem sup_identity_identity_unit (U : N.toSubmoduleSystem.Sub Unit) : supIdentity r (U.pow ι) = (supIdentity r U).pow ι := by
  rw [univ_identity_range_gt_rel, univ_identity_range_gt_rel, Finset.apply_sup_eq_sup_comp (supIdentity r) (sup_identity_identity_sup_closed r) (sup_identity_eq_bot r)]
  exact Finset.sup_congr rfl fun j _ => sup_identity_identity_to_submodule_system r _ U

theorem sup_identity_identity_algebra_map_submodules (A : N.toSubmoduleSystem.Sub ι) (C : N.toSubmoduleSystem.Sub κ) : supIdentity r (A.directSum C) = (supIdentity r A).directSum (supIdentity r C) := by
  classical
  rw [direct_sum_submodules_eq_matrix, direct_sum_submodules_eq_matrix, sup_identity_identity_sup_closed, sup_identity_identity_to_submodule_system, sup_identity_identity_to_submodule_system]

theorem antitone_antitone_const_gt (A : N.toSubmoduleSystem.Sub ι) : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => A ⊔ (algebraMapIdentity N q).pow ι :=
  sup_le_sup_span_bound_gt antitone_in_proof_algebra_map_submodules antitone_const

theorem sup_identity_eq_lim (A : N.toSubmoduleSystem.Sub ι) : supIdentity r A = r.lim fun q => A ⊔ (algebraMapIdentity N q).pow ι :=
  (r.lim_identity_antitone_lim antitone_in_proof_algebra_map_submodules antitone_const).symm

theorem rel_identity_algebra_map_submodules (A : N.toSubmoduleSystem.Sub ι) (hB : LimTendstoAtTopAntiData B) : r.N.rel (supIdentity r A) (supIdentity r B) = N.rel A B := by
  rw [supIdentity, supIdentity, r.rel antitone_const antitone_const, lengthInProof]
  simp only [iInf_const, dep_condition_eq]
  refine le_antisymm (iSup_le fun q => N.rel_bound A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q : ℕ, N.rel A (B ⊔ N.subShiftPreorder q ι)) hB.is_open_mem_target
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.rel_bound_trans A (B ⊔ N.subShiftPreorder q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.subShiftPreorder q ι)) q) le_rfl)

theorem sup_identity_iff_algebra_map_submodules (hB : LimTendstoAtTopAntiData B) : supIdentity r A ≤ supIdentity r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((rel_identity_algebra_map_submodules r A hB).symm.trans (r.N.rel_eq_zero_of_le h)), sup_identity_bound r⟩

theorem sup_identity_identity_comap_submodule (hA : LimTendstoAtTopAntiData A) (hB : LimTendstoAtTopAntiData B) : supIdentity r (A ⊓ B) = supIdentity r A ⊓ supIdentity r B := by
  refine le_antisymm (le_inf (sup_identity_bound r inf_le_left) (sup_identity_bound r inf_le_right)) ?_
  rw [sup_identity_eq_lim r A, sup_identity_eq_lim r B, ← r.inf (antitone_antitone_const_gt A) (antitone_antitone_const_gt B)]
  refine r.lim_bound ((antitone_antitone_const_gt A).degree_of_le_n (antitone_antitone_const_gt B)).anti antitone_const fun q => ?_
  simp only [dep_condition_eq]
  exact (hA.is_open_mem_target.degree_of_le_n hB.is_open_mem_target).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem sup_identity_identity_lim_tendsto_at_top_anti_data (t : Matrix κ ι R) (hC : LimTendstoAtTopAntiData C) : supIdentity r (C.comap t) = (supIdentity r C).comap t := by
  refine le_antisymm (comap_submodule_iff.1 ((sup_identity_identity_to_submodule_system r t _).ge.trans (sup_identity_bound r (comap_submodule_le_b t C)))) ?_
  rw [sup_identity_eq_lim r C, ← r.comap t (antitone_antitone_const_gt C)]
  refine r.lim_bound ((antitone_antitone_const_gt C).comap_submodule t).anti antitone_const fun q => ?_
  simp only [dep_condition_eq]
  exact MeasuredSubmoduleSystem.CondSuccCondition.tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm hC.is_open_mem_target
    (.of_forall fun _ => (N.rel_bound _ le_sup_left).trans (N.rel_bound_rel_identity t _ _))

variable (h : N.LamInProof)
include h

theorem sup_identity_identity_matrix (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    supIdentity r (A ⊓ C.comap t) = supIdentity r A ⊓ (supIdentity r C).comap t := by
  rw [sup_identity_identity_comap_submodule r (tails_tendsto_nat_cast_at_top_at_top h hA) ((tails_tendsto_nat_cast_at_top_at_top h hC).comap_submodule t), sup_identity_identity_lim_tendsto_at_top_anti_data r t (tails_tendsto_nat_cast_at_top_at_top h hC)]

omit h in
theorem sup_closed_sup_identity : SupClosed (supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, sup_identity_identity_sup_closed r A B⟩

theorem inf_closed_sup_identity : InfClosed (supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, sup_identity_identity_comap_submodule r (tails_tendsto_nat_cast_at_top_at_top h hA) (tails_tendsto_nat_cast_at_top_at_top h hB)⟩

def sublatticeSubAlgebraMapSubmodules (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleSystem.Sub ι) :=
  ⟨supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι)), sup_closed_sup_identity r, inf_closed_sup_identity r h⟩

theorem sup_identity_membership (hA : A ∈ N.L ι) : supIdentity r A ∈ sublatticeSubAlgebraMapSubmodules r h ι := ⟨A, hA, rfl⟩

theorem surjective_gt_sublattice_sub : Function.Surjective fun A : N.L ι => (⟨_, sup_identity_membership r h A.2⟩ : sublatticeSubAlgebraMapSubmodules r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def sublatticeSubSymm (ι : Type) [Fintype ι] : N.L ι ≃o sublatticeSubAlgebraMapSubmodules r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A : N.L ι => (⟨_, sup_identity_membership r h A.2⟩ : sublatticeSubAlgebraMapSubmodules r h ι))
    fun _ B => sup_identity_iff_algebra_map_submodules r (tails_tendsto_nat_cast_at_top_at_top h B.2)) (surjective_gt_sublattice_sub r h)

@[simp] theorem sublattice_sub_eq_sup_identity_algebra_map_submodules (A : N.L ι) : (sublatticeSubSymm r h ι A).1 = supIdentity r A.1 := rfl

def sublatticeSubTaggedFunctionalRealization (s : ℝ) (ι : Type) [Fintype ι] : sublatticeSubAlgebraMapSubmodules r h ι ≃o sublatticeSubAlgebraMapSubmodules r h ι :=
  ((sublatticeSubSymm r h ι).symm.trans (N.shift s ι)).trans (sublatticeSubSymm r h ι)

theorem sublattice_sub_identity (s : ℝ) (A : N.L ι) : sublatticeSubTaggedFunctionalRealization r h s ι (sublatticeSubSymm r h ι A) = sublatticeSubSymm r h ι (N.shift s ι A) := by
  simp only [sublatticeSubTaggedFunctionalRealization, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem sublattice_sub_eq_sup_identity (s : ℝ) {S : sublatticeSubAlgebraMapSubmodules r h ι} (A : N.L ι) (e : S.1 = supIdentity r A.1) :
    (sublatticeSubTaggedFunctionalRealization r h s ι S).1 = supIdentity r (N.shift s ι A).1 := by
  rw [show S = sublatticeSubSymm r h ι A from Subtype.ext e, sublattice_sub_identity, sublattice_sub_eq_sup_identity_algebra_map_submodules]

theorem t_mem_sublattice_sub (S : ℕ → r.N.toSubmoduleSystem.Sub ι) (T : r.N.toSubmoduleSystem.Sub ι) (hS : ∀ n, S n ∈ sublatticeSubAlgebraMapSubmodules r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ sublatticeSubAlgebraMapSubmodules r h ι := by
  choose a ha e using hS
  have fwd : r.N.CondSuccCondition atTop S fun _ => T := .tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm lim (.of_forall fun _ => le_self_add)
  have traceEqSum : r.N.CondSuccCondition atTop (fun _ => T) S := .tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := exists_lim_sig (fun n => (⟨a n, ha n⟩ : N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h (ha n)), ← rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h (ha m)), e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.rel_bound_trans _ T _) (r.N.rel_bound_trans _ T _)).trans_eq ?_
    ac_rfl
  have transferBind : r.N.CondSuccCondition atTop S fun _ => supIdentity r b.1 := .tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm hb (.of_forall fun n => by
    rw [← e, rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h b.2)]
    exact le_self_add)
  have hAtTopEqOfForall : r.N.CondSuccCondition atTop (fun _ => supIdentity r b.1) S := .tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm hb (.of_forall fun n => by
    rw [← e, rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.e_real_le_deg (hAtTopEqOfForall.trans fwd)) (r.N.e_real_le_deg (traceEqSum.trans transferBind))⟩

def norm : LatticeSystem.{u} R where
  toCompleteMeasuredSubmoduleSystem := r.N
  o := supIdentity r N.o
  L ι _ := sublatticeSubAlgebraMapSubmodules r h ι
  pow_mem ι _ := ⟨_, N.pow_mem ι, sup_identity_identity_unit r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← sup_identity_identity_unit, rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h hA), rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h (N.pow_mem ι))]
    exact N.fin A hA
  inf_comap_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_comap_mem t A hA B hB, sup_identity_identity_matrix r h t hA hB⟩
  map_sup_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem t A hA B hB, by rw [sup_identity_identity_sup_closed, sup_identity_identity_to_submodule_system]⟩
  map_mem' t s htsImpl := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s htsImpl).1 A hA, sup_identity_identity_to_submodule_system r t A⟩,
      ⟨_, (N.map_mem' t s htsImpl).2 A hA, sup_identity_identity_lim_tendsto_at_top_anti_data r s (tails_tendsto_nat_cast_at_top_at_top h hA)⟩]
  directSum_mem := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.directSum_mem A hA B hB, sup_identity_identity_algebra_map_submodules r A B⟩
  closed := t_mem_sublattice_sub r h
  shift s ι _ := sublatticeSubTaggedFunctionalRealization r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (sublatticeSubSymm r h ι).surjective S
    rw [sublattice_sub_identity, sublattice_sub_identity, sublattice_sub_identity, N.shift_add]
  rel_shift_shift s ι _ S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSubSymm r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSubSymm r h ι).surjective T
    simp only [sublattice_sub_identity, sublattice_sub_eq_sup_identity_algebra_map_submodules]
    rw [rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h B.2), rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h (N.shift s ι B).2), N.rel_shift_shift]
  pow_le_shift_and_rel_eq s ι _ hs := by
    rw [sublattice_sub_eq_sup_identity r h s ⟨_, N.pow_mem ι⟩ (sup_identity_identity_unit r N.o).symm, ← sup_identity_identity_unit, rel_identity_algebra_map_submodules r _ (tails_tendsto_nat_cast_at_top_at_top h (N.pow_mem ι))]
    exact ⟨sup_identity_bound r (N.pow_le_shift_and_rel_eq s ι hs).1, (N.pow_le_shift_and_rel_eq s ι hs).2⟩
  shift_map_sup s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSubSymm r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSubSymm r h κ).surjective T
    rw [sublattice_sub_eq_sup_identity r h s ⟨_, N.map_sup_mem t A.1 A.2 B.1 B.2⟩ (by rw [sup_identity_identity_sup_closed, sup_identity_identity_to_submodule_system]; rfl), N.shift_map_sup,
      sup_identity_identity_sup_closed, sup_identity_identity_to_submodule_system, sublattice_sub_identity, sublattice_sub_identity, sublattice_sub_eq_sup_identity_algebra_map_submodules, sublattice_sub_eq_sup_identity_algebra_map_submodules]
  shift_inf_comap s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSubSymm r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSubSymm r h κ).surjective T
    rw [sublattice_sub_eq_sup_identity r h s ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩ (sup_identity_identity_matrix r h t A.2 B.2).symm, N.shift_inf_comap,
      sup_identity_identity_matrix r h t (N.shift s ι A).2 (N.shift s κ B).2, sublattice_sub_identity, sublattice_sub_identity, sublattice_sub_eq_sup_identity_algebra_map_submodules, sublattice_sub_eq_sup_identity_algebra_map_submodules]
  shift_map_and_comap s ι κ _ _ _ t t' httImpl S := by
    obtain ⟨A, rfl⟩ := (sublatticeSubSymm r h ι).surjective S
    rw [sublattice_sub_eq_sup_identity r h s ⟨_, (N.map_mem' t t' httImpl).1 A.1 A.2⟩ (sup_identity_identity_to_submodule_system r t A.1).symm,
      sublattice_sub_eq_sup_identity r h s ⟨_, (N.map_mem' t t' httImpl).2 A.1 A.2⟩ (sup_identity_identity_lim_tendsto_at_top_anti_data r t' (tails_tendsto_nat_cast_at_top_at_top h A.2)).symm,
      (N.shift_map_and_comap s t t' httImpl A).1, (N.shift_map_and_comap s t t' httImpl A).2, sup_identity_identity_to_submodule_system,
      sup_identity_identity_lim_tendsto_at_top_anti_data r t' (tails_tendsto_nat_cast_at_top_at_top h (N.shift s ι A).2), sublattice_sub_identity, sublattice_sub_eq_sup_identity_algebra_map_submodules]
    exact ⟨rfl, rfl⟩
  shift_directSum s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSubSymm r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSubSymm r h κ).surjective T
    rw [sublattice_sub_eq_sup_identity r h s ⟨_, N.directSum_mem A.1 A.2 B.1 B.2⟩ (sup_identity_identity_algebra_map_submodules r A.1 B.1).symm, N.shift_directSum, sup_identity_identity_algebra_map_submodules,
      sublattice_sub_identity, sublattice_sub_identity, sublattice_sub_eq_sup_identity_algebra_map_submodules, sublattice_sub_eq_sup_identity_algebra_map_submodules]

def topEqAlg : N.SubsemiringDep (norm r h) where
  e ι _ := sublatticeSubSymm r h ι
  rel _ _ A B := rel_identity_algebra_map_submodules r A.1 (tails_tendsto_nat_cast_at_top_at_top h B.2)
  o _ _ := Subtype.ext (sup_identity_identity_unit r N.o)
  shift s _ _ A := (sublattice_sub_identity r h s A).symm
  map t A _ _ := sup_identity_identity_to_submodule_system r t A.1
  comap_submodule_direct_sum_submodules t A B := sup_identity_identity_matrix r h t A.2 B.2
  specialize_direct_sum A B := sup_identity_identity_algebra_map_submodules r A.1 B.1

end ArithmeticProofFramework.DepCondition
