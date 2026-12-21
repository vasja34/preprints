-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
open SubmoduleSystem SubmoduleSystem.Sub

section prod
variable {I : Type} {M : I → SubmoduleSystem.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def submoduleSystemProductSubmodulesMvPolynomialIdentity (S : ∀ i, (M i).Sub ι) : (SubmoduleSystem.productSubmodules M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem iff_dite_eq_left (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (submoduleSystemProductSubmodulesMvPolynomialIdentity S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem arithmetic_action_identity_mv_polynomial_identity (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => arithmeticAction (∀ i, (M i).W) t x k i) = arithmeticAction (M i).W t fun k => x k i := by
  funext k
  simp [arithmetic_action_eq_sum]

theorem sub_eq_bot_mv_polynomial_identity : submoduleSystemProductSubmodulesMvPolynomialIdentity (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => sub_iff_s_identity.2 (funext₂ fun k i => congrFun (sub_iff_s_identity.1 ((iff_dite_eq_left _ x).1 hx i)) k)

theorem sub_eq_top_mv_polynomial_identity : submoduleSystemProductSubmodulesMvPolynomialIdentity (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (iff_dite_eq_left _ x).2 fun _ => x_mem_sub _

theorem forall_and_and_congr_gt (S T : ∀ i, (M i).Sub ι) : submoduleSystemProductSubmodulesMvPolynomialIdentity (fun i => S i ⊓ T i) = submoduleSystemProductSubmodulesMvPolynomialIdentity S ⊓ submoduleSystemProductSubmodulesMvPolynomialIdentity T :=
  a_eq_b fun x => (iff_dite_eq_left _ x).trans <|
    forall_and.trans (and_congr (iff_dite_eq_left S x).symm (iff_dite_eq_left T x).symm)

theorem iff_gt (S T : ∀ i, (M i).Sub ι) : submoduleSystemProductSubmodulesMvPolynomialIdentity (fun i => S i ⊔ T i) = submoduleSystemProductSubmodulesMvPolynomialIdentity S ⊔ submoduleSystemProductSubmodulesMvPolynomialIdentity T := by
  refine a_eq_b fun x => (iff_dite_eq_left _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ add_iff_s_identity.symm)
  · choose y hy z hz e using fun i => add_iff_s_identity.1 (h i)
    exact ⟨fun k i => y i k, (iff_dite_eq_left _ _).2 hy, fun k i => z i k, (iff_dite_eq_left _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact add_iff_s_identity.2 ⟨_, (iff_dite_eq_left _ _).1 hy i, _, (iff_dite_eq_left _ _).1 hz i, rfl⟩

theorem dite_eq_left_gt_mv_polynomial_identity (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    submoduleSystemProductSubmodulesMvPolynomialIdentity (fun i => (S i).map t) = (submoduleSystemProductSubmodulesMvPolynomialIdentity S).map t := by
  refine a_eq_b fun x => (iff_dite_eq_left _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => spec_iff_top.1 (h i)
    exact ⟨fun k i => y i k, (iff_dite_eq_left _ _).2 hy,
      funext₂ fun k i => congrFun ((arithmetic_action_identity_mv_polynomial_identity t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (iff_dite_eq_left _ _).1 hy i, (arithmetic_action_identity_mv_polynomial_identity t y i).symm⟩

theorem comap_submodule_identity_mv_polynomial_identity (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    submoduleSystemProductSubmodulesMvPolynomialIdentity (fun i => (S i).comap t) = (submoduleSystemProductSubmodulesMvPolynomialIdentity S).comap t :=
  a_eq_b fun x => (iff_dite_eq_left _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [arithmetic_action_identity_mv_polynomial_identity t x i]; exact submodule_system_iff_arithmetic_action) (iff_dite_eq_left S (arithmeticAction _ t x)).symm

theorem unfold_univ_gt_mv_polynomial_identity (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    submoduleSystemProductSubmodulesMvPolynomialIdentity (fun i => det_ne_zero_trunc_comap_eq q fun j => U j i) = det_ne_zero_trunc_comap_eq q fun j => submoduleSystemProductSubmodulesMvPolynomialIdentity (U j) := by
  classical
  unfold det_ne_zero_trunc_comap_eq
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact sub_eq_bot_mv_polynomial_identity
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [iff_gt, ih]
    exact congrArg (· ⊔ _) (dite_eq_left_gt_mv_polynomial_identity _ _)

theorem unfold_univ_gt (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    submoduleSystemProductSubmodulesMvPolynomialIdentity (fun i => mvPolynomialIffEval p fun j => K j i) = mvPolynomialIffEval p fun j => submoduleSystemProductSubmodulesMvPolynomialIdentity (K j) := by
  classical
  unfold mvPolynomialIffEval
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact sub_eq_top_mv_polynomial_identity
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [forall_and_and_congr_gt, ih]
    exact congrArg (· ⊓ _) (comap_submodule_identity_mv_polynomial_identity _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R)

theorem key_sub {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → MeasuredSubmoduleSystem.{0} ℚ) (U : C → ∀ i, (M i).toSubmoduleSystem.Sub Unit) (K : R → ∀ i, (M i).toSubmoduleSystem.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (det_ne_zero_trunc_comap_eq q fun j => U (a j) i) (mvPolynomialIffEval p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (PreorderSubMonotoneTagData r) := by
  obtain ⟨N, φ, -, hφ⟩ := FiniteMassSubmoduleSystem.tendsto_iff_app_ultrafilter 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (submoduleSystemProductSubmodulesMvPolynomialIdentity S)) (φ.app ι (submoduleSystemProductSubmodulesMvPolynomialIdentity T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (iff_dite_eq_left S) (iff_dite_eq_left T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (submoduleSystemProductSubmodulesMvPolynomialIdentity (U a)), fun b => φ.app Unit (submoduleSystemProductSubmodulesMvPolynomialIdentity (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).rel_eq_zero_of_le)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).rel_eq_zero_of_le)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [unfold_univ_gt_mv_polynomial_identity, unfold_univ_gt, app_identity_tagged_functional_realization, app_identity_product_submodules] at this

def finsetInclusion (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem ultrafilter_at_top (h : ∀ (s : Finset C) (t : Finset R), Nonempty (PreorderSubMonotoneTagData (r.pull (finsetInclusion s) (finsetInclusion t)))) :
    Nonempty (PreorderSubMonotoneTagData r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, PreorderSubMonotoneTagData (r.pull (finsetInclusion i.1) (finsetInclusion i.2.1)) := fun i => (h i.1 i.2.1).some
  refine key_sub r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toMeasuredSubmoduleSystem)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotoneSymm e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotoneMvPolynomialIdentity e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
