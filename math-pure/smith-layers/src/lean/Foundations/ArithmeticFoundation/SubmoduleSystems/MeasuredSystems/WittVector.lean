-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.Congr

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u
open SubmoduleSystem

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def tendstoGt (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_tendsto_gt (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (tendstoGt 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem tendsto_gt_eq_c (c : ℝ≥0∞) : tendstoGt 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_tendsto_gt 𝒰 _) tendsto_const_nhds

theorem tendsto_gt_identity_measured_systems (a b : I → ℝ≥0∞) : tendstoGt 𝒰 (fun i => a i + b i) = tendstoGt 𝒰 a + tendstoGt 𝒰 b :=
  tendsto_nhds_unique (tendsto_tendsto_gt 𝒰 _) ((tendsto_tendsto_gt 𝒰 a).add (tendsto_tendsto_gt 𝒰 b))

variable (M : I → MeasuredSubmoduleSystem.{u} R)

def tendstoGtRelWittVector {ι : Type} [Fintype ι] (X Y : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι) : ℝ≥0∞ :=
  tendstoGt 𝒰 fun i => (M i).rel (productComponent X i) (productComponent Y i)

theorem tendsto_gt_identity_witt_vector (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) :
    tendstoGtRelWittVector 𝒰 M (productSubmodulesSub S) (productSubmodulesSub T) = tendstoGt 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [tendstoGtRelWittVector, s_identity_product_submodules, s_identity_product_submodules]

theorem submodule_system_gt_rel : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem) (tendstoGtRelWittVector 𝒰 M) where
  rel_eq_zero {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := bijective_sub.2 X
    obtain ⟨T, rfl⟩ := bijective_sub.2 Y
    simp only [tendsto_gt_identity_witt_vector, fun i => (M i).rel_eq_zero_of_le (iff_sub_iff_sub.1 h i), tendsto_gt_eq_c]
  hRelIdentity X Y := by
    obtain ⟨S, rfl⟩ := bijective_sub.2 X
    obtain ⟨T, rfl⟩ := bijective_sub.2 Y
    simp only [← map_inf_sub_eq, tendsto_gt_identity_witt_vector, Pi.inf_apply, MeasuredSubmoduleSystem.rel_inf]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := bijective_sub.2 X
    obtain ⟨T, rfl⟩ := bijective_sub.2 Y
    obtain ⟨U, rfl⟩ := bijective_sub.2 Z
    simp only [tendsto_gt_identity_witt_vector, fun i => (M i).rel_add (iff_sub_iff_sub.1 h i) (iff_sub_iff_sub.1 h' i), tendsto_gt_identity_measured_systems]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := bijective_sub.2 X
    obtain ⟨T, rfl⟩ := bijective_sub.2 Y
    simp only [← sub_theore_gt, ← comap_submodule_identity_measured_systems, ← map_sup_sub_eq, tendsto_gt_identity_witt_vector, Pi.sup_apply, MeasuredSubmoduleSystem.rel_map]

def ultra : MeasuredSubmoduleSystem.{u} R := .subringLinearMap _ (tendstoGtRelWittVector 𝒰 M) (submodule_system_gt_rel 𝒰 M)
end Ultra

section Closure
variable {M : SubmoduleSystem.{u} R} {Q : MeasuredSubmoduleSystem.{u} R} (φ : M.Hom Q.toSubmoduleSystem)

theorem rel_gt_witt_vector : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  rel_eq_zero h := Q.rel_eq_zero_of_le (φ.mono h)
  hRelIdentity A B := by rw [φ.app_identity, Q.rel_inf]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.app_sup, φ.app_map, φ.app_comap, Q.rel_map]

def StepIciData (X : Q.toSubmoduleSystem.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def submoduleWittVector (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], StepIciData φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem submodule_iff_witt_vector [i : Fintype ι] {X : Q.toSubmoduleSystem.Sub ι} : X.1 ∈ submoduleWittVector φ ι ↔ StepIciData φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem app_in_proof_witt_vector (A : M.Sub ι) : StepIciData φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem submodule_in_proof_witt_vector : SubmoduleBotMemInfMemBotMemData R Q.W (submoduleWittVector φ) where
  bot_mem ι _ := (submodule_iff_witt_vector (X := ⊥)).2 (by simpa using app_in_proof_witt_vector φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (submodule_iff_witt_vector (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_gt_inst_complete_space_sub hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (submodule_iff_witt_vector (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_gt_cauchy_seq_tendsto_const_nhds hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (submodule_iff_witt_vector (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.app_map] using tendsto_gt_matrix t hA⟩
  aMemComap t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (submodule_iff_witt_vector (X := Sub.comap t ⟨_, hX⟩)).2
      ⟨fun n => (A n).comap t, by simpa only [φ.app_comap] using tendsto_gt_comap_submodule t hA⟩

def submoduleSystemSubringLinearMap : SubmoduleSystem.{u} R := .subringLinearMap Q.W (submoduleWittVector φ) (submodule_in_proof_witt_vector φ)

def submoduleSystemWittVector : (submoduleSystemSubringLinearMap φ).Hom Q.toSubmoduleSystem where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl

def submoduleSystemMeasuredSystems : M.Hom (submoduleSystemSubringLinearMap φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, submodule_iff_witt_vector.2 (app_in_proof_witt_vector φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_identity A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_eq_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_eq_bot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)

def submoduleSystemRelGt : MeasuredSubmoduleSystem.{u} R := .subringLinearMap (submoduleSystemSubringLinearMap φ) _ (rel_gt_witt_vector (submoduleSystemWittVector φ))

theorem gen_eq_aeval (X : (submoduleSystemRelGt φ).toSubmoduleSystem.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((submoduleSystemWittVector φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (submodule_iff_witt_vector (X := (submoduleSystemWittVector φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem cauchy_seq_in_proof_witt_vector {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem e_nn_real_inv_pos (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (submoduleSystemRelGt φ).IsComplete :=
  cauchy_seq_tendsto_const_nhds fun ι _ X hX => by
    choose A hA using fun n : ℕ => gen_eq_aeval φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have is_open_mem_target : Tendsto (fun n => (φ.app ι (A n), (submoduleSystemWittVector φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (submoduleSystemWittVector φ).app ι (X n) := cauchy_seq_iff_rel.2 (cauchy_seq_iff_rel.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchy_seq_in_proof_witt_vector hX' is_open_mem_target)
    exact ⟨⟨Y.1, submodule_iff_witt_vector.2 ⟨A, hY⟩⟩, filter_iff.2 (filter_iff.1 (hY.congr_uniformity is_open_mem_target) :)⟩
end Closure

def wittVectorMeasuredSystems (𝒰 : Ultrafilter ℕ) (M : MeasuredSubmoduleSystem.{u} R) : M.toSubmoduleSystem.Hom (ultra 𝒰 fun _ => M).toSubmoduleSystem :=
  Hom.productHom fun _ => Hom.idImpl M.toSubmoduleSystem

theorem ultra_eq_rel (𝒰 : Ultrafilter ℕ) (M : MeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub ι) :
    (ultra 𝒰 fun _ => M).rel ((wittVectorMeasuredSystems 𝒰 M).app ι A) ((wittVectorMeasuredSystems 𝒰 M).app ι B) = M.rel A B :=
  (tendsto_gt_identity_witt_vector 𝒰 (fun _ => M) _ _).trans (tendsto_gt_eq_c 𝒰 _)

theorem tendsto_in_proof_witt_vector {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : MeasuredSubmoduleSystem.{u} R}
    {A : ℕ → M.toSubmoduleSystem.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (ultra 𝒰 fun _ => M).toSubmoduleSystem.Sub ι) (fun n => (wittVectorMeasuredSystems 𝒰 M).app ι (A n)) atTop
      (𝓝 (productSubmodulesSub A)) := by
  refine filter_iff.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (tendsto_gt_identity_witt_vector 𝒰 (fun _ => M) _ _) (tendsto_gt_identity_witt_vector 𝒰 (fun _ => M) _ _)).trans
    (tendsto_gt_identity_measured_systems 𝒰 _ _).symm).trans_le (le_of_tendsto (tendsto_tendsto_gt 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem algebraic_independent_le_card (M : MeasuredSubmoduleSystem.{u} R) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := wittVectorMeasuredSystems (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := surjective_eq_rel (submoduleSystemRelGt δ) <| e_nn_real_inv_pos δ fun ι _ A hA =>
    ⟨_, tendsto_in_proof_witt_vector Nat.hyperfilter_le_atTop (by simpa only [cauchy_seq_iff_rel, δ, ultra_eq_rel] using hA)⟩
  refine ⟨N, φ.comp (submoduleSystemMeasuredSystems δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (ultra_eq_rel _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := gen_eq_aeval δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end ArithmeticProofFramework.RelAddEdistTheory
