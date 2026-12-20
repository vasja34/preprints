-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.GradedFamily
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.KroneckerMatrices
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iff_key_inf {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact inf_iff.trans (by simp)

theorem submodule_system_eq_sub {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    SubmoduleSystem.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (galois_connection_sub_order_on_submodules t)

theorem a_eq_b_app_sub {A B : M.Sub ι} (h : A ≤ B) (h' : rank B ≤ rank A) : A = B :=
  RealValuedLattice.a_eq_b_directed_partial_sups (L := M.Sub ι) h h'

theorem add_bound_app_sub (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact add_iff_s_identity.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arithmetic_action_identity_submodule_system s t x).symm⟩

theorem sum_le_b_app_sub {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (add_bound_app_sub _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem sub_inf_bot_eq {t : Matrix κ ι K} (ht : comap t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    rank (M := M) (A.map t) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, ht, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem comap_submodule_eq_bot_app_sub [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : comap t (⊥ : M.Sub ι) = ⊥ :=
  comap_submodule_eq_bot (Matrix.nonsing_inv_mul t ht.isUnit)

theorem comap_submodule_eq_a [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).comap t = A := by
  rw [algebra_map_eq_i, comap_submodule_eq_bot_app_sub ht, sup_bot_eq]

theorem comap_submodule_identity_app_sub [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.comap t = A.map t⁻¹ :=
  (comap_submodule_identity (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem comap_submodule_eq_a_app_sub [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.comap t).map t = A := by
  rw [comap_submodule_identity_app_sub ht, h_identity, Matrix.mul_nonsing_inv t ht.isUnit, SubmoduleSystem.Sub.matrix_eq_s]

theorem comap_submodule_inf_comm_eq {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : comap t (⊥ : M.Sub κ) = ⊥) (hJImpl : comap J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    rank B = rank (M := M) (B.map J) + rank (M := M) (B.comap t) := by
  rw [rank_eq_rank_map_add_rank_inf_ker J B, hJImpl, inf_comm, ← comap_submodule_eq_sub, sub_inf_bot_eq ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def subAppSub (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).comap (selImpl K (f j))

theorem iff_app {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (subAppSub f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [subAppSub, iff_key_inf, comap_submodule_iff_order_on_submodules]

theorem iff_iff_forall_and_gt (A B : ∀ j, M.Sub (τ j)) :
    subAppSub f A ⊓ subAppSub f B = subAppSub f fun j => A j ⊓ B j :=
  a_eq_b fun x => by simp only [iff_iff, iff_app, forall_and]

theorem iff_app_le {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ subAppSub f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (iff_app f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem arithmetic_action_identity_app_sub (t : Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W t x = ∑ j, arithmeticAction M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, arithmetic_action_eq_sum, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem b_bound_app_sub {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (subAppSub f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmetic_action_identity_app_sub hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (iff_app f).1 hx j, rfl⟩

open Classical in
private theorem insert_eq_bot (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    rank (subAppSub f fun i => if i ∈ insert j s then A i else ⊥) =
      rank (A j) + rank (subAppSub f fun i => if i ∈ s then A i else ⊥) := by
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl K (f j))]
  congr 2
  · refine le_antisymm (comap_submodule_iff.2 fun x hx => comap_submodule_iff_order_on_submodules.2 ?_) fun y hy => ?_
    · simpa using (iff_app f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine sel_iff.2 ⟨x, (iff_app f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine a_eq_b fun x => ?_
    simp only [iff_iff, iff_app, comap_submodule_iff_order_on_submodules]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem sum_identity_app_sub (A : ∀ j, M.Sub (τ j)) : rank (subAppSub f A) = ∑ j, rank (A j) := by
  classical
  have h : ∀ s : Finset J, rank (subAppSub f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, rank (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (subAppSub f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => sub_iff_s_identity.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (sub_iff_s_identity.1 ((iff_app f).1 hx p.1)) p.2
      simp [this, FiniteMassSubmoduleSystem.rank_bot]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert insert_eq_bot hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
include hφ

theorem app_i_sup_congr (A : M.Sub ι) : rank (M := N) (φ.app ι A) = rank A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → rank (M := N) (φ.app ι A) = rank A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => sub_iff_s_identity.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.app_eq_bot, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot]
    | insert j s _ ih =>
      intro A hA
      rw [rank_eq_rank_map_add_rank_inf_ker (selImpl K fun _ : Unit => j) A, rank_eq_rank_map_add_rank_inf_ker (selImpl K fun _ : Unit => j) (φ.app ι A), ← φ.app_map, hφ,
        ← ih (A ⊓ _), φ.app_identity, φ.app_comap, φ.app_eq_bot]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (sub_iff_s_identity.1 (comap_submodule_iff_order_on_submodules.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem app_i_sup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := CompleteRankLattice.monotone_directed_eq (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [sub_card_eq, app_i_sup_congr φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
