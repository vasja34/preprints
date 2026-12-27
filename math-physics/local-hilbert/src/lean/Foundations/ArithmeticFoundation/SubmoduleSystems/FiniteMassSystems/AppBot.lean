-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M N : SubmoduleSystem.{u} R} {ι : Type} [hι : Fintype ι]

structure SubBotInfAppData (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.comap t ∈ C ι

theorem bot_inf_gt (𝒰 : Set (M.Sub Unit)) : SubBotInfAppData fun ι _ => {A | GeneratedBy 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace SubBotInfAppData
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem ring_hom_iff_bind (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : SubBotInfAppData C)
include h

theorem range_gt : SubmoduleBotMemInfMemBotMemData R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (ring_hom_iff_bind ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (ring_hom_iff_bind (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (ring_hom_iff_bind (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (ring_hom_iff_bind (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  aMemComap := fun t A ⟨a, ha⟩ => (ring_hom_iff_bind (Sub.comap t ⟨A, a⟩)).2 (h.comap t ha)

def linearIndependentEqInl : SubmoduleSystem.{u} R :=
  SubmoduleSystem.subringLinearMap M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.range_gt

def finsetInclusion : h.linearIndependentEqInl.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl

theorem range_inclusion_app : Set.range (h.finsetInclusion.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (ring_hom_iff_bind A).2 hA⟩, rfl⟩⟩

theorem generated_mem {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.linearIndependentEqInl where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (ring_hom_iff_bind _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_identity A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_eq_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_eq_bot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)
end SubBotInfAppData

theorem Hom.app_gt_app_bot (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    SubBotInfAppData fun ι _ => {B | ∃ A, GeneratedBy 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, .bot ι, φ.app_eq_bot⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.app_identity A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.app_sup A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.app_map t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.app_comap t A⟩

theorem Hom.pow_identity_app_bot (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : GeneratedBy 𝒰 ι B) :
    ∃ A, GeneratedBy 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.app_gt_app_bot 𝒱).generated_mem (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem closed_under_generated (h : SubmoduleSystem.SubBotInfAppData C) : SubmoduleSystem.SubBotInfAppData fun ι _ => RealValuedLattice.rankClosure (L := M.Sub ι) (C ι) where
  bot ι _ := RealValuedLattice.subset_rank_closure _ (h.bot ι)
  inf a b := RealValuedLattice.inf_closed_in_proof (fun _ a _ b => h.inf a b) a b
  sup a b := RealValuedLattice.sup_closed_in_proof (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (rank_distance_image_le t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.comap t, h.comap t hB, (comap_submodule_bound t A B).trans_lt d⟩

theorem rel_gt (h : SubmoduleSystem.SubBotInfAppData C) :
    SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem h.linearIndependentEqInl fun A B => M.rel (h.finsetInclusion.app _ A) (h.finsetInclusion.app _ B) where
  rel_eq_zero l := M.rel_eq_zero_of_le (h.finsetInclusion.mono l)
  hRelIdentity A B := by rw [h.finsetInclusion.app_identity, M.rel_inf]
  rel_add l l' := M.rel_add (h.finsetInclusion.mono l) (h.finsetInclusion.mono l')
  rel_map t A B := by rw [h.finsetInclusion.app_sup, h.finsetInclusion.app_map, h.finsetInclusion.app_comap, M.rel_map]

theorem b_membership_app_bot {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ RealValuedLattice.rankClosure s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [rel_eq_enn_real_lattice_system, rel_eq_enn_real_lattice_system, ← ENNReal.ofReal_add (RealValuedLattice.rel_nonneg ..) (RealValuedLattice.rel_nonneg ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [RealValuedLattice.sup_comm_inf_comm_eq, RealValuedLattice.rank_distance_eq_rel_add_rel]

theorem sub_rel (h : SubmoduleSystem.SubBotInfAppData C) (hc : ∀ ι [Fintype ι], RealValuedLattice.rankClosure (L := M.Sub ι) (C ι) ⊆ C ι) : StrictSubRelRelMapDataMeasuredSubmoduleSystem
    (MeasuredSubmoduleSystem.subringLinearMap h.linearIndependentEqInl (fun A B => M.rel (h.finsetInclusion.app _ A) (h.finsetInclusion.app _ B)) (rel_gt h)) where
  strict e := M.strict e
  complete := MeasuredSubmoduleSystem.cauchy_seq_tendsto_const_nhds fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exists_lim_sig (fun n => h.finsetInclusion.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.range_inclusion_app.ge (hc ι (b_membership_app_bot (fun n => h.range_inclusion_app.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
