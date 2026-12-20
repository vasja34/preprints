-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialFlatBound
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SupremumOnFiniteSets

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open KroneckerMapTraceEnd SumFiberwiseProdNeZeroIffTheory
open Flat (vleft)

theorem vleft_bound_decidable_eq {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup T wt + ((vleft fun v : (insert q S : Finset V) => y v) - vleft fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup (rationalInProof {u} q c T) fun v a => wt v a.1 := by
  have honeImpl {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v hvImpl v' hv'
    rw [mem_singleton.1 hvImpl, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine GNonnegMonoGNonnegData.s_sup_le_b _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : IsRationalTensorRestriction (zMemRange (fun _ a => a) T n τ) (aevalEqRange T wt n b) := by
    refine prod_boole_one_mul (fun v a => IteNeRightIffCondition a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (value_ne_zero_aeval_eq_range hz).1
    rw [unfold_gt, ite_eq_left hz, aevalEqRange, ite_eq_left fun v => (hz v).support_eq_height (wt v)]
  have hCutEqMin := hres.lam_ne_zero hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := polynomial_bound_polynomial_flat_bound F ρ' (aevalEqRange T wt n b) hCutEqMin (fun g x => by simp [aevalEqRange, tensorPower, ρ', hT, hw]) S
    (fun v hvImpl x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (polynomialGNonneg F.toTensorValuation y).add_le_s_sup_aeval_eq_range ((sum_eq_single_mem_univ (singleton_nonempty u) (honeImpl T c) q).lam_ne_zero h0)
      (fun v a => wt v a.1)
      ((sum_eq_single_mem_univ (c := c') (singleton_nonempty u) (honeImpl _ c') q).lam_ne_zero hCutEqMin)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [prod_ite_zero_funext_iff_gt]
        simp only [rationalInProof, aevalEqRange, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.finrank_bound hres y
    have h4 : gNonneg wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [polynomial_g_nonneg_eq_polynomial] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' hvImpl]
      · rw [Function.update_of_ne h]
    have hAevalEqPow (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v hvImpl (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [aevalEqRange, tensorPower, hwt, hAevalEqPow]

variable (F : Flat) (a : KroneckerMapTraceEnd) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → EuclideanPlane)

open Classical in
def inrInlFamBox (D : Finset Q) (z : ∀ v, (a.recGt v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def disjSumInProof (S : Finset a.V) (D : Finset Q) : Finset (a.recGt v₀ c q).V := S.disjSum D

theorem inl_identity_fam_box (z : ∀ v, (a.recGt v₀ c q).X v) : (a.recGt v₀ c q).supportLeUniv z = a.supportLeUniv fun v => z (.inl v) := by
  have : (a.recGt v₀ c q).supportLeUniv z = ∑ v : a.V ⊕ Q, (a.recGt v₀ c q).wt v (z v) + a.finsuppStrictBound := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.finsuppStrictBound) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem inr_inl_identity_univ : inrInlFamBox a v₀ c q univ = (a.recGt v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem inr_inl_eq_inr_fam_box (D : Finset Q) (p : Q) (z : ∀ v, (a.recGt v₀ c q).X v) : inrInlFamBox a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then inrInlFamBox a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem disj_sum_eq_insert (S : Finset a.V) (D : Finset Q) (p : Q) :
    disjSumInProof a v₀ c q S (insert p D) = insert (.inr p) (disjSumInProof a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem vleft_identity_planar_tensor_families (S : Finset a.V) :
    (vleft fun v : disjSumInProof a v₀ c q S ∅ => (a.recGt v₀ c q).y v) = vleft fun v : S => a.y v := by
  refine vleft_identity_exists_flat _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, hvImpl⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 hvImpl⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 hvImpl) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem vleft_identity_fam_box (S : Finset a.V) :
    (vleft fun v : disjSumInProof a v₀ c q S univ => (a.recGt v₀ c q).y v) = vleft (Sum.elim (fun v : S => a.y v) q) := by
  refine vleft_identity_exists_flat _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, hvImpl⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 hvImpl⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem inr_inl_fam_box (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.MatrixTranslateIsSymmPhaseCases ((a.recGt v₀ c q).evalIffShift (inrInlFamBox a v₀ c q D)) := by
  classical
  refine MatrixTranslateIsSymmPhaseCases.eqv_in_proof_card_bound ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (inl_identity_fam_box a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem inr_inl_ne_zero (h0 : a.T ≠ 0) (D : Finset Q) : inrInlFamBox a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  MatrixTranslateIsSymmPhaseCases.lam_ne_zero (inr_inl_fam_box a v₀ c q D fun _ _ => c (x v₀)) h0

theorem inr_inl_univ : a.MatrixTranslateIsSymmPhaseCases (a.recGt v₀ c q) := by
  have := inr_inl_fam_box a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [inr_inl_identity_univ] at this

theorem inr_inl_planar_tensor_families : ((a.recGt v₀ c q).evalIffShift (inrInlFamBox a v₀ c q ∅)).MatrixTranslateIsSymmPhaseCases a :=
  MatrixTranslateIsSymmPhaseCases.finite_range_bdd_above (a := (a.recGt v₀ c q).evalIffShift (inrInlFamBox a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (inl_identity_fam_box a v₀ c q z).le

def inrInlPlanarTensorFamilies (D : Finset Q) : ℝ := ((a.recGt v₀ c q).evalIffShift (inrInlFamBox a v₀ c q D)).zModMaskRightNeZeroOfMul F

theorem inr_inl_identity_planar_tensor_families (h0 : a.T ≠ 0) : inrInlPlanarTensorFamilies F a v₀ c q ∅ = a.zModMaskRightNeZeroOfMul F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (MatrixTranslateIsSymmPhaseCases.z_mod_bound F (inr_inl_planar_tensor_families a v₀ c q) (inr_inl_ne_zero a v₀ c q h0 ∅))
    (MatrixTranslateIsSymmPhaseCases.z_mod_bound F (inr_inl_fam_box a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem inr_inl_identity_fam_box : inrInlPlanarTensorFamilies F a v₀ c q univ = (a.recGt v₀ c q).zModMaskRightNeZeroOfMul F := by
  rw [inrInlPlanarTensorFamilies, inr_inl_identity_univ]
  rfl

variable (c : ∀ v, a.X v → M)

def famBoxPlanarTensorFamilies : ∀ v, (a.recGt v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem inr_inl_bound_fam_box (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : inrInlPlanarTensorFamilies F a v₀ (c v₀) q (insert p D) ≤ inrInlPlanarTensorFamilies F a v₀ (c v₀) q D +
      ((vleft fun v : disjSumInProof a v₀ (c v₀) q S (insert p D) => (a.recGt v₀ (c v₀) q).y v) -
        vleft fun v : disjSumInProof a v₀ (c v₀) q S D => (a.recGt v₀ (c v₀) q).y v) * Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ disjSumInProof a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have hlab (z) (hz : inrInlFamBox a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ disjSumInProof a v₀ (c v₀) q S D, famBoxPlanarTensorFamilies a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := s_sup_bound_supremum_on_finite_sets F.toTensorValuation (inr_inl_ne_zero a v₀ (c v₀) q h0 D) (a.recGt v₀ (c v₀) q).y (a.recGt v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (famBoxPlanarTensorFamilies a v₀ q c) (fun z hz u hu v hvImpl => (hlab z hz u hu).trans (hlab z hz v hvImpl).symm) (.inr p)
  have h2 := (polynomialGNonneg F.toTensorValuation (a.recGt v₀ (c v₀) q).y).s_sup_bound_to_tensor_valuation
    (T := rationalInProof (disjSumInProof a v₀ (c v₀) q S D) (.inr p) (famBoxPlanarTensorFamilies a v₀ q c) (inrInlFamBox a v₀ (c v₀) q D))
    (fun v x => (x, famBoxPlanarTensorFamilies a v₀ q c v x)) (fun z => ?_) (inr_inl_ne_zero a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.recGt v₀ (c v₀) q).wt) (wt := fun v x => (a.recGt v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [vleft_identity, vleft_identity, ← disj_sum_eq_insert] at h1
    exact (add_le_add_left (h2.trans h1) a.finsuppStrictBound).trans_eq (add_right_comm ..)
  · rw [inr_inl_eq_inr_fam_box]
    by_cases hz : inrInlFamBox a v₀ (c v₀) q D z = 0
    · simp only [rationalInProof, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (hlab z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem vleft_bound_fam_box (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.recGt v₀ (c v₀) q).zModMaskRightNeZeroOfMul F ≤ a.zModMaskRightNeZeroOfMul F +
      (vleft (Sum.elim (fun v : S => a.y v) q) - vleft fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : inrInlPlanarTensorFamilies F a v₀ (c v₀) q D ≤ a.zModMaskRightNeZeroOfMul F +
      ((vleft fun v : disjSumInProof a v₀ (c v₀) q S D => (a.recGt v₀ (c v₀) q).y v) - vleft fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [inr_inl_identity_planar_tensor_families F a v₀ _ q h0, vleft_identity_planar_tensor_families, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [inr_inl_bound_fam_box F a v₀ q c h0 S hc h₀ D p]
  simpa only [inr_inl_identity_fam_box, vleft_identity_fam_box] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem inr_inl_bound_planar_tensor_families (D : Finset Q) {p : Q} (hp : p ∉ D) : inrInlPlanarTensorFamilies F a v₀ (c v₀) q D +
    ((vleft fun v : disjSumInProof a v₀ (c v₀) q univ (insert p D) => (a.recGt v₀ (c v₀) q).y v) -
      vleft fun v : disjSumInProof a v₀ (c v₀) q univ D => (a.recGt v₀ (c v₀) q).y v) * Real.log (Fintype.card M) ≤
    inrInlPlanarTensorFamilies F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ disjSumInProof a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) hvImpl
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) hvImpl
    · exact ⟨v, fun h => hvImpl (inr_mem_disjSum.2 h), rfl⟩
  have hD := inr_inl_ne_zero a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.recGt v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := vleft_bound_decidable_eq F ρ' hD (fun g z => ?_) (wt := (a.recGt v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (disjSumInProof a v₀ (c v₀) q univ D) (fun v hvImpl z m => ?_) (fun v hvImpl m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (famBoxPlanarTensorFamilies a v₀ q c) hc (a.recGt v₀ (c v₀) q).y (.inr p)
  · have h2 := (polynomialGNonneg F.toTensorValuation (a.recGt v₀ (c v₀) q).y).s_sup_bound_to_tensor_valuation (X := fun v => (a.recGt v₀ (c v₀) q).X v × M)
      (S := rationalInProof {.inl v₀} (.inr p) (famBoxPlanarTensorFamilies a v₀ q c) (inrInlFamBox a v₀ (c v₀) q D))
      (T := inrInlFamBox a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((sum_eq_single_mem_univ (singleton_nonempty _) (fun x _ v hvImpl v' hv' => by
        rw [mem_singleton.1 hvImpl, mem_singleton.1 hv']) _).lam_ne_zero hD)
      (ws := fun v x => (a.recGt v₀ (c v₀) q).wt v x.1) (wt := (a.recGt v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← disj_sum_eq_insert] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.finsuppStrictBound)
    · rw [inr_inl_eq_inr_fam_box]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v hvImpl
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v hvImpl
    rfl

theorem vleft_bound_planar_tensor_families : a.zModMaskRightNeZeroOfMul F + (vleft (Sum.elim a.y q) - vleft a.y) * Real.log (Fintype.card M) ≤
    (a.recGt v₀ (c v₀) q).zModMaskRightNeZeroOfMul F := by
  have e₀ : (vleft fun v : (univ : Finset a.V) => a.y v) = vleft a.y :=
    vleft_identity_exists_flat _ _ (by ext; simp)
  have e₁ : vleft (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = vleft (Sum.elim a.y q) :=
    vleft_identity_exists_flat _ _ (by ext; simp)
  have key (D : Finset Q) : a.zModMaskRightNeZeroOfMul F +
      ((vleft fun v : disjSumInProof a v₀ (c v₀) q univ D => (a.recGt v₀ (c v₀) q).y v) - vleft a.y) *
        Real.log (Fintype.card M) ≤ inrInlPlanarTensorFamilies F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [inr_inl_identity_planar_tensor_families F a v₀ _ q h0, vleft_identity_planar_tensor_families, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [inr_inl_bound_planar_tensor_families F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [inr_inl_identity_fam_box, vleft_identity_fam_box, e₁] using key univ
end

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
