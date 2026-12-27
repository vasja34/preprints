-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.Length

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] (M : FiniteMassSubmoduleSystem.{u} R)
abbrev Sub (ι : Type) := M.toSubmoduleSystem.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def rank (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_is_lub_finite_mass_submodule_system_sub (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := RelAddEdistTheory.exists_is_lub s
theorem exists_is_glb_finite_mass_submodule_system_sub (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := RelAddEdistTheory.exists_is_glb s
theorem rank_sup_add_rank_inf (A B : M.Sub ι) : rank (A ⊔ B) + rank (A ⊓ B) = rank A + rank B := RelAddEdistTheory.add_identity_lattice_systems_and_degrees A B
theorem strict_mono_rank : StrictMono (rank : M.Sub ι → ℝ) := RelAddEdistTheory.strict_mono_sub_length
theorem tendsto_bound_finite_mass_submodule_system_sub (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => rank (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => rank (a n)) atTop (𝓝 (rank b)) := RelAddEdistTheory.tendsto_bound_length a h
theorem tendsto_bound_transition_map (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => rank (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => rank (a n)) atTop (𝓝 (rank b)) := RelAddEdistTheory.tendsto_bound_lattice_systems_and_degrees a h
theorem rank_bot : rank (⊥ : M.Sub ι) = 0 := by rw [rank, M.rel_eq_zero_of_le le_rfl]; rfl
instance : CompleteRankLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toSubmoduleSystem.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toSubmoduleSystem.Sub ι))
  sSup s := (exists_is_lub_finite_mass_submodule_system_sub s).choose
  sInf s := (exists_is_glb_finite_mass_submodule_system_sub s).choose
  isLUB_sSup s := (exists_is_lub_finite_mass_submodule_system_sub s).choose_spec
  isGLB_sInf s := (exists_is_glb_finite_mass_submodule_system_sub s).choose_spec
  val := rank
  val_sup_add_val_inf := rank_sup_add_rank_inf
  strict := strict_mono_rank
  up := tendsto_bound_finite_mass_submodule_system_sub
  down := tendsto_bound_transition_map
  val_bot := rank_bot
theorem sub_card_eq (A : M.Sub ι) : val A = rank A := rfl
def mass (M : FiniteMassSubmoduleSystem.{u} R) : ℝ := rank (⊤ : M.Sub Unit)
theorem rank_top_eq_card_mul_mass : rank (⊤ : M.Sub ι) = Fintype.card ι * M.mass := by
  rw [rank, RelAddEdistTheory.rel_eq_card_length, ENNReal.toReal_mul, ENNReal.toReal_natCast, mass, rank]
theorem rank_eq_rank_map_add_rank_inf_ker (t : Matrix κ ι R) (A : M.Sub ι) : rank A = rank (A.map t) + rank (A ⊓ SubmoduleSystem.Sub.comap t ⊥) :=
  RelAddEdistTheory.add_identity_length (RelAddEdistTheory.rel_map_comap _ t A ⊥)
theorem rank_direct_sum (A : M.Sub ι) (B : M.Sub κ) : rank (A.directSum B : M.Sub (ι ⊕ κ)) = rank A + rank B := by
  rw [rank, RelAddEdistTheory.rel_identity_direct_sum, ENNReal.toReal_add (RelAddEdistTheory.rel_distinct _ _) (RelAddEdistTheory.rel_distinct _ _), rank, rank]
abbrev F (M : FiniteMassSubmoduleSystem.{u} R) := L2Filtration (M.Sub Unit)
theorem rel_distinct (A B : M.Sub ι) : M.rel A B ≠ ∞ := RelAddEdistTheory.rel_distinct A B
theorem rel_eq_enn_real_lattice_system (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (RealValuedLattice.rel A B) := by
  have h : RealValuedLattice.rel A B = (M.rel A B).toReal := sub_eq_of_eq_add (RelAddEdistTheory.rel_identity_length A B)
  rw [h, ENNReal.ofReal_toReal (rel_distinct A B)]
theorem rel_identity_unit_translation (A B : M.Sub ι) : (M.rel A B).toReal = RealValuedLattice.rel A B := by
  rw [rel_eq_enn_real_lattice_system, ENNReal.toReal_ofReal (RealValuedLattice.rel_nonneg A B)]
theorem matrix_eq_range : ArithmeticProofFramework.totalRank (M.Sub Unit) = M.mass := rfl
theorem sub_eq_card_bot_lt_step : ArithmeticProofFramework.totalRank (M.Sub ι) = Fintype.card ι * M.mass := rank_top_eq_card_mul_mass
theorem submodule_system_eq_sum {J : Type} [Fintype J] (A : J → M.Sub ι) : rank (SubmoduleSystem.Sub.pi A : M.Sub (ι × J)) = ∑ j, rank (A j) := by
  rw [rank, ← SubmoduleSystem.Sub.sub_eq_bot_order_on_submodules, M.rel_identity_measured_systems, ENNReal.toReal_sum fun _ _ => rel_distinct _ _]
  rfl
theorem sub_eq_card_finite_mass_submodule_system_sub (U : M.Sub Unit) : rank (U.pow ι : M.Sub ι) = Fintype.card ι * rank U := by
  rw [rank, ← SubmoduleSystem.Sub.sub_eq_bot_exacts, RelAddEdistTheory.rel_eq_card_measured_systems, ENNReal.toReal_mul, ENNReal.toReal_natCast, rank]
theorem sub_bound_matrix_eq_inl (t : Matrix κ ι R) (A : M.Sub ι) : rank (A.map t : M.Sub κ) ≤ rank A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (rank_eq_rank_map_add_rank_inf_ker t A).ge
theorem sub_identity_finite_mass_submodule_system_sub (f : M.toSubmoduleSystem.subalgebraEnd) (A : M.Sub ι) :
    rank A = rank (A.subRealValuedLattice f : M.Sub ι) + rank (A ⊓ SubmoduleSystem.Sub.subKillScalar f ⊥) :=
  RelAddEdistTheory.add_identity_length (RelAddEdistTheory.rel_identity_to_submodule_system _ f A ⊥)
theorem rank_distance_image_le (t : Matrix κ ι R) (A B : M.Sub ι) : RealValuedLattice.rankDistance (A.map t : M.Sub κ) (B.map t) ≤ RealValuedLattice.rankDistance A B := by
  simp only [RealValuedLattice.rank_distance_eq_rel_add_rel, ← rel_identity_unit_translation]
  gcongr
  exacts [rel_distinct _ _, M.rel_bound_finite_mass_submodule_system t A B, rel_distinct _ _, M.rel_bound_finite_mass_submodule_system t B A]
theorem comap_submodule_bound (t : Matrix κ ι R) (A B : M.Sub κ) :
    RealValuedLattice.rankDistance (A.comap t : M.Sub ι) (B.comap t) ≤ RealValuedLattice.rankDistance A B := by
  simp only [RealValuedLattice.rank_distance_eq_rel_add_rel, ← rel_identity_unit_translation]
  gcongr
  exacts [rel_distinct _ _, M.rel_bound_rel_identity t A B, rel_distinct _ _, M.rel_bound_rel_identity t B A]
theorem submodule_system_eq_sub {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) := (SubmoduleSystem.Sub.galois_connection_sub_order_on_submodules t).l_iSup
theorem comap_i_inf_impl {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).comap t : M.Sub ι) = ⨅ j, ((A j).comap t : M.Sub ι) := (SubmoduleSystem.Sub.galois_connection_sub_order_on_submodules t).u_iInf
theorem of_finite_sup_univ_eq_i_sup_eq {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, SubmoduleSystem.Sub.sup_identity_order_on_submodules]
theorem submodule_system_identity_length (t : Matrix κ ι R) (U : ι → M.Sub Unit) : (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U i) : M.Sub κ) =
    (SubmoduleSystem.Sub.pi U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext ((of_finite_sup_univ_eq_i_sup_eq _).trans (RelAddEdistTheory.submodule_system_identity_length t U))
theorem sub_le_card_finite_mass_submodule_system_sub (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) := by
  simp only [sub_card_eq, sub_eq_card_finite_mass_submodule_system_sub, mul_sub, le_refl]
def subFiniteMassSubmoduleSystemSub (ι : Type) [Fintype ι] (x : M.F) : L2Filtration (M.Sub ι) :=
  L2Filtration.stepStepGt ⟨SubmoduleSystem.Sub.pow ι, fun _ _ => SubmoduleSystem.Sub.span_bound_left⟩ (Fintype.card ι) sub_le_card_finite_mass_submodule_system_sub SubmoduleSystem.Sub.sub_eq_top_left SubmoduleSystem.Sub.sub_eq_bot_exacts x
@[simp] theorem step_identity_finite_mass_submodule_system_sub (x : M.F) (a : ℝ) : (subFiniteMassSubmoduleSystemSub ι x).step a = (x.step a).pow ι := rfl

def SubAppCondition {M N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), rank (M := N) (φ.app ι A) = rank A
namespace SubAppCondition
variable {M N P : FiniteMassSubmoduleSystem.{u} R} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (h : SubAppCondition φ)
theorem id_impl (M : FiniteMassSubmoduleSystem.{u} R) : SubAppCondition (SubmoduleSystem.Hom.idImpl M.toSubmoduleSystem) := fun _ _ _ => rfl
include h
theorem comp {ψ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem} (h' : SubAppCondition ψ) : SubAppCondition (ψ.comp φ) := fun ι _ A => (h' ι _).trans (h ι A)
theorem rel_in_proof_finite_mass_submodule_system_sub (A B : M.Sub ι) : RealValuedLattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RealValuedLattice.rel A B := by
  simp only [RealValuedLattice.rel, sub_card_eq, ← φ.app_identity, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_enn_real_lattice_system, rel_eq_enn_real_lattice_system, h.rel_in_proof_finite_mass_submodule_system_sub]
theorem rank_distance_app (A B : M.Sub ι) : RealValuedLattice.rankDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RealValuedLattice.rankDistance A B := by
  rw [RealValuedLattice.rank_distance_eq_rel_add_rel, RealValuedLattice.rank_distance_eq_rel_add_rel, h.rel_in_proof_finite_mass_submodule_system_sub, h.rel_in_proof_finite_mass_submodule_system_sub]
theorem valuation_iff_comap {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun l => RealValuedLattice.a_le_b ((h.rel_in_proof_finite_mass_submodule_system_sub A B).symm.trans (RealValuedLattice.rel_eq_zero l)).le, φ.mono⟩
theorem injective_algebra_map : Function.Injective (φ.app ι) := fun _ _ e => le_antisymm (h.valuation_iff_comap.1 e.le) (h.valuation_iff_comap.1 e.ge)
theorem mass_eq : N.mass = M.mass := by rw [FiniteMassSubmoduleSystem.mass, ← φ.app_eq_top, h, FiniteMassSubmoduleSystem.mass]
theorem app_i_sup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  RelAddEdistTheory.i_sup_le_order_hom_class_eq (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
theorem app_identity_finite_mass_submodule_system_sub {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  RelAddEdistTheory.le_i_inf_order_hom_class_eq (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
end SubAppCondition
theorem cone_sub {M N : FiniteMassSubmoduleSystem.{u} R} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : SubAppCondition φ := fun ι _ A => by
  rw [rank, ← φ.app_eq_bot, h, rank]
def mapFiltration {M N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
    (x : M.F) : N.F :=
  L2Filtration.mapRankPreserving (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
