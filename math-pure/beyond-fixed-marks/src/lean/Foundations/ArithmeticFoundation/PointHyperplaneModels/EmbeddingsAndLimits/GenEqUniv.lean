-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.GenClosure
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.FiniteMassSubmoduleSystem
open RadialMetricAction
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {ι : Type} [Fintype ι]

theorem app_sub (h : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A) (A B : M.Sub ι) :
    RealValuedLattice.rankDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RealValuedLattice.rankDistance A B := by
  change rank (M := N) (φ.app ι A ⊔ φ.app ι B) - rank (M := N) (φ.app ι A ⊓ φ.app ι B) = rank (A ⊔ B) - rank (A ⊓ B)
  rw [← φ.app_sup, ← φ.app_identity, h, h]

theorem app_injective (h : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A) : Function.Injective (φ.app ι) :=
  fun A B e => RealValuedLattice.eq_of_rel_add_rel_eq_zero (L := M.Sub ι) (by rw [← app_sub φ h, e, RealValuedLattice.value_eq_zero_directed_partial_sups])

theorem app_identity_gen_eq_univ {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.app_eq_sup _ A

theorem app_sub_gen_eq_univ {ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} {𝒰 : Set (M.Sub Unit)} (hgen : M.genClosure 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A) (hψ : ∀ A : M.Sub ι, rank (M := N) (ψ.app ι A) = rank A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine RealValuedLattice.eq_of_rel_add_rel_eq_zero (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RealValuedLattice.rank_distance_nonneg _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have triImpl := RealValuedLattice.rel_triangle (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [app_sub φ hφ, φ.app_identity_real_valued_lattice h hB, app_sub ψ hψ, RealValuedLattice.sup_comm_inf_comm_eq B] at triImpl
  linarith

variable (h : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
theorem matrix_identity_gen_eq_univ (x y : M.F) : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y := matrix_identity_distance_under_scaling (isometry_cone φ h) (cone_eq_zero φ h) x y
theorem cone_identity_gen_eq_univ (x : M.F) : (mapFiltration φ h x).firstMoment = x.firstMoment := L2Filtration.measurable_snd_eq _ _ _ x
theorem cone_iff {x y : M.F} : L2Filtration.IsOpposite (mapFiltration φ h x) (mapFiltration φ h y) ↔ L2Filtration.IsOpposite x y := by
  rw [L2Filtration.IsOpposite, L2Filtration.IsOpposite, ← cone_identity, ← cone_eq_zero φ h, (isometry_cone φ h).injective.eq_iff]
theorem cone_in_proof_gen_eq_univ {n n' x : M.F} (o : L2Filtration.IsOpposite n n') (k : L2Filtration.PairingsCancelOnSteps n n' x) :
    L2Filtration.PairingsCancelOnSteps (mapFiltration φ h n) (mapFiltration φ h n') (mapFiltration φ h x) := by
  rw [((cone_iff φ h).2 o).s_eq_step, matrix_identity_gen_eq_univ, matrix_identity_gen_eq_univ]
  exact (o.s_eq_step x).1 k

theorem cone_eq_y {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, mapFiltration φ h x = y := by
  choose s hs using hy
  have inj := app_injective φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.app_identity, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have eval_bound_in_proof : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [sub_card_eq, h, one_mul, le_refl]
  have hStepIdentityDistBound : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, sub_card_eq, sub_card_eq, h]
  have matrix_eq_range : ArithmeticProofFramework.totalRank (M.Sub Unit) = ArithmeticProofFramework.totalRank (N.Sub Unit) := by
    rw [ArithmeticProofFramework.totalRank, ArithmeticProofFramework.totalRank, sub_card_eq, sub_card_eq, ← h, φ.app_eq_top]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, L2Filtration.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteRankLattice.directed_semilattice_sup_eq (L' := N.Sub Unit) mono eval_bound_in_proof dir]
    simp only [hs]
  · rw [CompleteRankLattice.monotone_directed_eq (L' := N.Sub Unit) mono eval_bound_in_proof anti.directed_le, φ.app_eq_top]
    simp only [hs]
    exact y.top
  · rw [CompleteRankLattice.directed_semilattice_sup_eq (L' := N.Sub Unit) mono eval_bound_in_proof anti.directed_ge, φ.app_eq_bot]
    simp only [hs]
    exact y.bot
  · simpa only [hStepIdentityDistBound] using y.integrableOn_Ioi_mul_val
  · simpa only [hStepIdentityDistBound, matrix_eq_range] using y.integrableOn_Iio_mul_sub_val
end Isometric

section Gen
variable (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem gen_app (A : (M.gen 𝒰).Sub ι) : rank (M := M) ((M.genGenClosure 𝒰).app ι A) = rank A := rfl
theorem range_iff_gen_eq_univ {A : M.Sub ι} : A ∈ Set.range ((M.genGenClosure 𝒰).app ι) ↔ A ∈ M.genClosure 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem a_membership_gen_eq_univ {A : M.Sub ι} (h : SubmoduleSystem.GeneratedBy 𝒰 ι A) : A ∈ M.genClosure 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [RealValuedLattice.value_eq_zero_directed_partial_sups]⟩

variable {M 𝒰}
theorem submodule_system_eq_b {N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : SubmoduleSystem.GeneratedBy 𝒰 ι B) :
    ∃ A, SubmoduleSystem.GeneratedBy 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.app_eq_bot⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.app_identity A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.app_sup A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.app_map t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.app_comap t A⟩

theorem gen_eq_univ {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.genGenClosure 𝒰).app Unit V = U) :
    (M.gen 𝒰).genClosure 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.range_iff_gen_eq_univ 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := submodule_system_eq_b (M.genGenClosure 𝒰) h hB
  exact ⟨B', hB', by rwa [app_sub _ (M.gen_app 𝒰)] at d⟩
end Gen

end ArithmeticProofFramework.FiniteMassSubmoduleSystem
