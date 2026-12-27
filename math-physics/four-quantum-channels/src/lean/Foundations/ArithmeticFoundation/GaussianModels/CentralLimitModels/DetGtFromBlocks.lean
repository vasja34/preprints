-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.LimConstAddLe
import ArithmeticFoundation.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory
open RadialMetricAction IsCompleteCAT0


section IsCMCondition
variable {N : Type} [CoordinateAlphabet N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N} {x x' : PartitionPath N}

theorem is_admissible_in_proof_det_gt_from_blocks (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩

theorem add_identity_det_gt_from_blocks (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + f (FilteredColumnSystem.twoColumnTest x' x (-ϑ)) := by
  have le : ∀ {x x' : PartitionPath N}, Q x → Q x' → ∀ ϑ, f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + f (FilteredColumnSystem.twoColumnTest x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have hvImpl := is_admissible_in_proof_det_gt_from_blocks hx' hx (-ϑ)
      have raise := h.raise _ ϑ hvImpl
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨hvImpl.1, hvImpl.2⟩ (is_admissible_in_proof_det_gt_from_blocks hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.withShifts]
      · rintro (_ | _) (_ | _) <;> simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.withShifts]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def completionIdentity (ϑ : ℝ) : ℝ := (f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (f (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)

theorem completion_identity_identity_completion_identity : completionIdentity f x x' = completionIdentity f x' x := funext fun _ => add_comm _ _

theorem completion_identity_identity_equiv (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) :
    completionIdentity f (x.move g) (x'.move g) = completionIdentity f x x' := by
  have e : ∀ {x x' : PartitionPath N}, Q x → Q x' → ∀ ϑ, f (FilteredColumnSystem.twoColumnTest (x.move g) (x'.move g) ϑ) = f (FilteredColumnSystem.twoColumnTest x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (is_admissible_in_proof_det_gt_from_blocks hx hx' ϑ) hg]
      simp only [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.mapLabels, apply_ite (PartitionPath.move g)]
  funext ϑ
  rw [completionIdentity, e hx hx', e hx' hx, completionIdentity]

theorem completion_identity_identity_column_functional_axioms (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.IsFiltrationOn I) (hI' : x'.IsFiltrationOn I)
    {w : PartitionPath N} (hw : Q w) (hw' : w.IsFiltrationOn I') (hd : Disjoint I I') : completionIdentity f (x.add w) (x'.add w) = completionIdentity f x x' := by
  have e : ∀ {x x' : PartitionPath N}, Q x → Q x' → x.IsFiltrationOn I → x'.IsFiltrationOn I → ∀ ϑ,
      f (FilteredColumnSystem.twoColumnTest (x.add w) (x'.add w) ϑ) = f (FilteredColumnSystem.twoColumnTest x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (is_admissible_in_proof_det_gt_from_blocks hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.mapLabels, apply_ite fun y : PartitionPath N => y.add w]
  funext ϑ
  rw [completionIdentity, e hx hx' hI hI', e hx' hx hI' hI, completionIdentity]

variable [DecidableEq N]

theorem max_identity_det_gt_from_blocks (R : ClosedSubUZeroData Q f) (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : L2Point.shiftedRelativeRank n n' ϑ = f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ := by
  have shift : (ShiftLattice.shift ϑ n'.pt).1 = R.T.scale (-ϑ) n'.pt.1 := by
    rw [R.T.scale_eq_shift_neg, neg_neg]
    rfl
  have idx := ClosedSubmoduleSystem.comap_distinct_eq_integral_identity n.pt.2 (n.pt ⊓ ShiftLattice.shift ϑ n'.pt).2
  rw [ClosedSubmoduleSystem.comapDistinct, Sublattice.coe_inf, R.T.rel_inf, R.T.rel_eq_zero_of_le inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.rel_eq_enn_real_enn_real hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem completion_identity_eq_add (R : ClosedSubUZeroData Q f) (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : completionIdentity f x x' = fun ϑ => L2Point.shiftedRelativeRank n n' ϑ + L2Point.shiftedRelativeRank n' n ϑ :=
  funext fun ϑ => by rw [max_identity_det_gt_from_blocks R h hx hx' hn hn', max_identity_det_gt_from_blocks R h hx' hx hn' hn, completionIdentity]
end IsCMCondition

section MonotoneColIsModularLatticeData
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G : L2Point L)
theorem value_nonneg_det_gt_from_blocks (r : ℝ) : 0 ≤ L2Point.shiftedRelativeRank F G r := RealValuedLattice.rel_nonneg _ _
theorem antitone_in_proof_det_gt_from_blocks : Antitone (L2Point.shiftedRelativeRank F G) := fun _ _ h => RealValuedLattice.rel_bound _ (G.monotone_gt_shift h)
theorem dist_eq_ioi_det_gt_from_blocks : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (L2Point.shiftedRelativeRank F G r + L2Point.shiftedRelativeRank G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (value_nonneg_det_gt_from_blocks F G r) (value_nonneg_det_gt_from_blocks G F r)))
end MonotoneColIsModularLatticeData

section Cube
variable {q : ℕ} {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex}

variable (x) in
def expIdentity (A : Finset (Fin q)) (s : Fin q → Bool) : PartitionPath MixedAlphabetIndex := PartitionPath.mprInProof A fun i => (x (s i)).mv_polynomial_iff_aeval_arithmetic_action i

variable (I) in
def detGtFromBlocks (A : Finset (Fin q)) : Finset MixedAlphabetIndex := A.biUnion fun i => I.image (MixedAlphabetIndex.supIdentity i)

private theorem disjoint_image_det_gt_from_blocks {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (MixedAlphabetIndex.supIdentity i)) (I.image (MixedAlphabetIndex.supIdentity j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (MixedAlphabetIndex.sup_identity_iff e).1).symm

theorem disjoint_image_central_limit_models {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (MixedAlphabetIndex.supIdentity i)) (detGtFromBlocks I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => disjoint_image_det_gt_from_blocks fun e => h (e ▸ hj)

theorem exp_identity_identity_central_limit_models (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    expIdentity x (insert i A) s = ((x (s i)).mv_polynomial_iff_aeval_arithmetic_action i).add (expIdentity x A s) := PartitionPath.insert_identity A i _

theorem exp_identity_identity_det_gt_from_blocks {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    expIdentity x A (Function.update s i b) = expIdentity x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).mv_polynomial_iff_aeval_arithmetic_action j t = (x (s j)).mv_polynomial_iff_aeval_arithmetic_action j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [expIdentity, PartitionPath.mprInProof, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).IsFiltrationOn I)
include hx

theorem exp_identity_det_gt_from_blocks (A : Finset (Fin q)) (s : Fin q → Bool) : (expIdentity x A s).IsFiltrationOn (detGtFromBlocks I A) :=
  PartitionPath.bi_union_in_proof A _ _ (fun _ _ => (hx _).mv_polynomial_iff_aeval_arithmetic_action _) fun _ _ _ _ => disjoint_image_det_gt_from_blocks

variable {f : ColumnFunctional MixedAlphabetIndex} (h : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f)
include h

theorem completion_identity_identity_det_gt_from_blocks (c : ℕ) (b : Bool) : completionIdentity f ((x b).mv_polynomial_iff_aeval_arithmetic_action c) ((x !b).mv_polynomial_iff_aeval_arithmetic_action c) = completionIdentity f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := move_identity_partition_paths c I
  rw [hg _ (hx _), hg _ (hx _), completion_identity_identity_equiv h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [completion_identity_identity_completion_identity, rfl]

theorem completion_identity_identity_central_limit_models (s : Fin q → Bool) (i : Fin q) :
    completionIdentity f (expIdentity x Finset.univ s) (expIdentity x Finset.univ (Function.update s i !s i)) = completionIdentity f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), exp_identity_identity_central_limit_models, exp_identity_identity_central_limit_models, exp_identity_identity_det_gt_from_blocks out, Function.update_self,
    completion_identity_identity_column_functional_axioms h ⟨_, (hx _).mv_polynomial_iff_aeval_arithmetic_action _⟩ ⟨_, (hx _).mv_polynomial_iff_aeval_arithmetic_action _⟩ ((hx _).mv_polynomial_iff_aeval_arithmetic_action _) ((hx _).mv_polynomial_iff_aeval_arithmetic_action _) ⟨_, exp_identity_det_gt_from_blocks hx _ s⟩
      (exp_identity_det_gt_from_blocks hx _ s) (disjoint_image_central_limit_models out), completion_identity_identity_det_gt_from_blocks hx h]
end Cube

section Zero
variable (Z : PowerInvariantGaussianModel) {x x' : PartitionPath MixedAlphabetIndex}

theorem dist_identity_is_finitely_supported_filtration (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) :
    Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : L2Filtration.jointRankMeasure (Z.F x) (Z.F x') = measureTaggedFunctionalRealization p q r :=
    L2Filtration.measure_identity _ _ fun a b => (real_identity_measure_eq_prod p q r a b).trans (h a b).symm
  rw [Z.rep.with_lp_identity aeval_iff_imp_map Z.model hx hx', law, max_identity_measure_eq_prod]
  rw [L2Filtration.dist_sq_eq_integral_sq_sub, law, integral_eq_pow]

theorem completion_identity_eq_dist (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    completionIdentity Z.J x x' = fun ϑ => 2 * gaussianPositivePart (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [completionIdentity, dist_identity_is_finitely_supported_filtration Z hx hx', dist_identity_is_finitely_supported_filtration Z hx' hx, dist_comm (Z.F x')]
  ring

theorem dist_identity_det_gt_from_blocks {I I' : Finset MixedAlphabetIndex} {y y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (hy : y.IsFiltrationOn I')
    (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset MixedAlphabetIndex} {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn A → ∀ a,
      SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.dist_identity_sublattice_bot_top_ici_data (Z.prod.p_eq_zero hd) (SubmoduleSystem.submodule_system_gt _) (SubmoduleSystem.submodule_system_gt _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.add_eq_range aeval_iff_imp_map Z.model ⟨I, hx⟩).1.trans
      (Z.rep.add_eq_range aeval_iff_imp_map Z.model ⟨I, hx'⟩).1.symm)

theorem integrable_on_eq_ioi_central_limit_models (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) : IntegrableOn (completionIdentity Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, completionIdentity Z.J x x' ϑ := Z.rep.integrable_on_eq_ioi aeval_iff_imp_map Z.model hx hx'

theorem dist_eq_card {q : ℕ} {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex} (hx : ∀ b, (x b).IsFiltrationOn I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (expIdentity x A s)) (Z.F (expIdentity x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [expIdentity, PartitionPath.empty_eq_aeval_iff]
  | insert i A hi ih =>
    rw [exp_identity_identity_central_limit_models, exp_identity_identity_central_limit_models, dist_identity_det_gt_from_blocks Z ((hx _).mv_polynomial_iff_aeval_arithmetic_action _) ((hx _).mv_polynomial_iff_aeval_arithmetic_action _) (exp_identity_det_gt_from_blocks hx _ _) (exp_identity_det_gt_from_blocks hx _ _)
      (disjoint_image_central_limit_models hi), ih, (integrable_on_eq_ioi_central_limit_models Z ⟨_, (hx _).mv_polynomial_iff_aeval_arithmetic_action _⟩ ⟨_, (hx _).mv_polynomial_iff_aeval_arithmetic_action _⟩).2,
      completion_identity_identity_det_gt_from_blocks hx Z.model.columnFunctionalAxioms, ← (integrable_on_eq_ioi_central_limit_models Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : PowerInvariantGaussianModel) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : PartitionPath MixedAlphabetIndex}
include hℓ

theorem log_le_c_det_gt_from_blocks {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ}
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) {C : ℝ} (hC : ∀ sh w, IsRowAllocation s.v sh w → logWeightPlusEntropy s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.primeDefectAxioms.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem completion_identity_bound_det_gt_from_blocks (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) : completionIdentity Z.J x x' ϑ - 2 ≤ completionIdentity (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : PartitionPath MixedAlphabetIndex}, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) - Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (log_le_c_det_gt_from_blocks Z hℓ (is_admissible_in_proof_det_gt_from_blocks hx hx' ϑ) fun _ _ => log_bound_tendsto_fst_normal).trans (Real.log_le_log two_pos two)
  rw [completionIdentity, completionIdentity]
  linarith [one hx hx', one hx' hx]

variable (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ))
include R

theorem integrable_on_eq_ioi_det_gt_from_blocks : ∃ n : {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} → R.T.X, ∀ x x', IntegrableOn (completionIdentity (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (completionIdentity (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ completionIdentity (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, completionIdentity (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.let_ib_gt hℓ
  choose n hn _ using fun x : {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} => R.c_distinct aeval_iff_imp_map Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [completion_identity_eq_add R hf.b_gt x.2 x'.2 (hn x) (hn x')]
  exact ⟨(L2Point.integrable_on_ioi _ _).add (L2Point.integrable_on_ioi _ _), (antitone_in_proof_det_gt_from_blocks _ _).add (antitone_in_proof_det_gt_from_blocks _ _),
    fun _ => add_nonneg (value_nonneg_det_gt_from_blocks _ _ _) (value_nonneg_det_gt_from_blocks _ _ _), dist_eq_ioi_det_gt_from_blocks _ _⟩

theorem ioi_bound_det_gt_from_blocks {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex} (hx : ∀ b, (x b).IsFiltrationOn I) :
    ∫ ϑ in Ioi 0, completionIdentity Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, completionIdentity (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := integrable_on_eq_ioi_det_gt_from_blocks Z hℓ R
  have plus : ∀ b, (x b).IsFinitelySupportedFiltration := fun b => ⟨I, hx b⟩
  refine ioi_le_a (integrable_on_eq_ioi_central_limit_models Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} :=
    fun s => ⟨expIdentity x Finset.univ s, _, exp_identity_det_gt_from_blocks hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, completionIdentity Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_card Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (integral_le_ioi ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact completion_identity_eq_dist Z (plus _) (plus _) ▸ (continuous_in_proof_lim_const_add_le _).const_mul 2
    · refine le_of_eq_of_le ?_ (completion_identity_bound_det_gt_from_blocks Z hℓ (y s).2 (y _).2 _)
      simp only [completion_identity_eq_dist Z (plus _) (plus _), completion_identity_eq_dist Z (y _).2 (y _).2, dist, mul_identity_lim_const_add_le pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, completionIdentity (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, completion_identity_identity_central_limit_models hx (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ)]
  have expIdentity := (Finset.sum_le_sum fun s _ => diag s).trans (dist_bound_cat0_geometry (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at expIdentity
  linarith [le_of_mul_le_mul_left expIdentity (Nat.cast_pos.2 Fintype.card_pos)]

theorem hx_model_eq (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) {ϑ : ℝ} (hValuePosLimConstAddLe : 0 ≤ ϑ) :
    Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) = Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) := by
  have le : ∀ {x x' : PartitionPath MixedAlphabetIndex}, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → ∀ ϑ, Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) :=
    fun hx hx' ϑ => Z.model.primeDefectAxioms.le ℓ hℓ _ (is_admissible_in_proof_det_gt_from_blocks hx hx' ϑ)
  obtain ⟨I, hI⟩ := PartitionPath.polynomial_ne_num (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := integrable_on_eq_ioi_det_gt_from_blocks Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := volume_restrict_eq int (integrable_on_eq_ioi_central_limit_models Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (ioi_bound_det_gt_from_blocks Z hℓ R hI) anti (completion_identity_eq_dist Z hx hx' ▸ (continuous_in_proof_lim_const_add_le _).const_mul 2) hValuePosLimConstAddLe
  rw [completionIdentity, completionIdentity] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end ArithmeticProofFramework.AntitoneIoiTheory
