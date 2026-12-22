-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProdOrderEmb
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.FamBox

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open KroneckerMapTraceEnd
open Flat (vleft)
variable (F : Flat) (a : KroneckerMapTraceEnd) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem ite_ne_right_iff_ne {a : KroneckerMapTraceEnd} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (lab a v₀ c n k).T z ≠ 0) : logLeFinrank c (z v₀) = k ∧ tensorPower n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem lab_pattern (n : ℕ) (k : M → ℕ) : (lab a v₀ c n k).MatrixTranslateIsSymmPhaseCases (pow a n) := by
  refine MatrixTranslateIsSymmPhaseCases.finite_range_bdd_above (a := lab a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, logLeFinrank c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (ite_ne_right_iff_ne hz).1

theorem lab_le_z_mod (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (lab a v₀ c n k).T ≠ 0) :
    (lab a v₀ c n k).zModMaskRightNeZeroOfMul F ≤ n * a.zModMaskRightNeZeroOfMul F :=
  (MatrixTranslateIsSymmPhaseCases.z_mod_bound F (lab_pattern a v₀ c n k) h).trans_eq (mul_identity_product_submodules F ha n)

theorem add_identity_triv (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.recPlanarTensorFamilies v₀ g).supportLeUniv x = a.supportLeUniv x + g (x v₀) := by
  have : (a.recPlanarTensorFamilies v₀ g).supportLeUniv x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.finsuppStrictBound := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), supportLeUniv, add_right_comm]

variable [Fintype M]

theorem lab_identity_symm (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (lab a v₀ c n k).T ≠ 0) :
    (lab (a.recPlanarTensorFamilies v₀ fun x => g (c x)) v₀ c n k).zModMaskRightNeZeroOfMul F = (lab a v₀ c n k).zModMaskRightNeZeroOfMul F + ∑ m, k m * g m := by
  classical
  have coeffExistsEvalIdentity (z : ∀ v, Fin n → a.X v) (hz : (lab a v₀ c n k).T z ≠ 0) :
      (pow (a.recPlanarTensorFamilies v₀ fun x => g (c x)) n).supportLeUniv z = (pow a n).supportLeUniv z + ∑ m, k m * g m := by
    refine (sum_identity_product_submodules ..).trans <| (sum_congr rfl fun i _ => add_identity_triv a v₀ _ _).trans ?_
    rw [sum_add_distrib, sum_identity_product_submodules, sum_identity_padic_tensor_valuations c (z v₀) g, (ite_ne_right_iff_ne hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (lab (a.recPlanarTensorFamilies v₀ fun x => g (c x)) v₀ c n k).MatrixTranslateIsSymmPhaseCases ((lab a v₀ c n k).up (∑ m, k m * g m)) :=
    MatrixTranslateIsSymmPhaseCases.finite_range_bdd_above (a := lab (a.recPlanarTensorFamilies v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((coeffExistsEvalIdentity z hz).trans (add_assoc ..)).le
  have h2 : ((lab a v₀ c n k).up (∑ m, k m * g m)).MatrixTranslateIsSymmPhaseCases (lab (a.recPlanarTensorFamilies v₀ fun x => g (c x)) v₀ c n k) :=
    MatrixTranslateIsSymmPhaseCases.finite_range_bdd_above (b := lab (a.recPlanarTensorFamilies v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((coeffExistsEvalIdentity z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (MatrixTranslateIsSymmPhaseCases.z_mod_bound F h1 h) (MatrixTranslateIsSymmPhaseCases.z_mod_bound F h2 h)).trans (add_assoc ..).symm

variable (Y : M → KroneckerMapTraceEnd)

theorem inl_identity_triv (z : ∀ v, (a.recInlKroneckerTrace v₀ c Y).X v) : (a.recInlKroneckerTrace v₀ c Y).supportLeUniv z = a.supportLeUniv (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).finsuppStrictBound + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.recInlKroneckerTrace v₀ c Y).supportLeUniv z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.recInlKroneckerTrace v₀ c Y).wt v (z v) + a.finsuppStrictBound := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (add_identity_triv a v₀ (fun x => (Y (c x)).finsuppStrictBound) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.recInlKroneckerTrace v₀ c Y).X v}

theorem pattern (hz : (lab (a.recInlKroneckerTrace v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(ringHomBound (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ ringHomBound (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := ite_ne_right_iff_ne hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [iff_order_emb_of_fin]
  exact iff_ite_ne_right_iff_exists_ne_zero_of_sum_ne (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(ringHomBound (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, OrderEmbOfFinCondition (ringHomBound (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem lab_identity_pattern : (lab (a.recInlKroneckerTrace v₀ c Y) (.inl v₀) c n k).T z =
    (lab a v₀ c n k).T (fun v => z (.inl v)) * (productSubmodules fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (product_submodules_prod_fiberwise Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem lab_identity_support_le_univ : (lab (a.recInlKroneckerTrace v₀ c Y) (.inl v₀) c n k).supportLeUniv z =
    (lab a v₀ c n k).supportLeUniv (fun v => z (.inl v)) + (productSubmodules fun m => pow (Y m) (k m)).supportLeUniv ξ := by
  refine (sum_identity_product_submodules (a.recInlKroneckerTrace v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => inl_identity_triv a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (sum_identity_product_submodules a n _).symm (elim_eq_product_submodules Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem lab_gt_pattern :
    ((lab a v₀ c n k).mul (productSubmodules fun m => pow (Y m) (k m))).MatrixTranslateIsSymmPhaseCases (lab (a.recInlKroneckerTrace v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.recInlKroneckerTrace v₀ c Y).X v} (hz : (lab (a.recInlKroneckerTrace v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, OrderEmbOfFinCondition P h (z (.inr p)) ξ) :
      OrderEmbOfFinCondition (ringHomBound (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = ringHomBound (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.iff_some_ne_none i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine MatrixTranslateIsSymmPhaseCases.eqv_in_proof_card_bound ⟨(a.recInlKroneckerTrace v₀ c Y).V, (a.recInlKroneckerTrace v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, OrderEmbOfFinCondition P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, OrderEmbOfFinCondition P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((lab_identity_pattern _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((lab_identity_support_le_univ _ hc).trans <| Eq.symm <| (inl_identity_mv_polynomial_matrix_loc ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.hc_eq_prod_order_emb h2
  · have h : ∀ m, #(ringHomBound (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (ite_ne_right_iff_ne (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => exists_extend_order_emb_of_fin (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.recInlKroneckerTrace v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (lab_identity_pattern (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def recGtPattern : KroneckerMapTraceEnd := a.recGt v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem inr_eq_inl_pattern {x : ∀ v, Fin n → (recGtPattern a v₀ c Y).X v}
    (hx : (lab (recGtPattern a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (ite_ne_right_iff_ne hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem lab_identity_trans {x : ∀ v, Fin n → (recGtPattern a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (lab (recGtPattern a v₀ c Y) (.inl v₀) c n k).T x = (lab a v₀ c n k).T fun v => x (.inl v) := by
  have h : tensorPower n (recGtPattern a v₀ c Y).T x = tensorPower n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem lab_identity_planar_tensor_families (x : ∀ v, Fin n → (recGtPattern a v₀ c Y).X v) :
    (lab (recGtPattern a v₀ c Y) (.inl v₀) c n k).supportLeUniv x = (lab a v₀ c n k).supportLeUniv fun v => x (.inl v) := by
  classical
  exact (sum_identity_product_submodules _ n x).trans ((sum_congr rfl fun i _ => inl_identity_fam_box ..).trans (sum_identity_product_submodules a n _).symm)

theorem lab_gt_planar_tensor_families : (lab (a.recInlKroneckerTrace v₀ c Y) (.inl v₀) c n k).MatrixTranslateIsSymmPhaseCases
    ((lab (recGtPattern a v₀ c Y) (.inl v₀) c n k).mul (productSubmodules fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.recInlKroneckerTrace v₀ c Y).X v} {x : ∀ v, Fin n → (recGtPattern a v₀ c Y).X v}
      (hx : (lab (recGtPattern a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, OrderEmbOfFinCondition (ringHomBound (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, OrderEmbOfFinCondition (ringHomBound (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [inr_eq_inl_pattern hx, e] at hξ
  refine MatrixTranslateIsSymmPhaseCases.eqv_in_proof_card_bound ⟨(a.recInlKroneckerTrace v₀ c Y).V, (a.recInlKroneckerTrace v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, OrderEmbOfFinCondition (ringHomBound (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, OrderEmbOfFinCondition (ringHomBound (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, OrderEmbOfFinCondition (ringHomBound μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(ringHomBound (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (logLeFinrank c) (hA (.inl v₀))).symm.trans (ite_ne_right_iff_ne h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(lab_identity_pattern h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (lab_identity_trans (inr_eq_inl_pattern h0)).trans (congrArg _ e),
      ((lab_identity_support_le_univ h hc).trans <| Eq.symm <| (inl_identity_mv_polynomial_matrix_loc ..).trans <| congrArg (· + _) <|
        (lab_identity_planar_tensor_families ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (inr_eq_inl_pattern (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (inr_eq_inl_pattern (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.some_injective_hc_eq
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => exists_ne_none_iff_exists_order_emb_of_fin (h p.1) (hp p)
    let x : ∀ v, Fin n → (recGtPattern a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((lab_identity_pattern h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (lab_identity_trans (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem product_submodules_ne_zero_pattern : (productSubmodules fun m => pow (Y m) (k m)).T ≠ 0 := product_submodules_ne_zero fun m => value_ne_zero_node_gt_add (hY m) _

theorem product_submodules_eq_z_mod : (productSubmodules fun m => pow (Y m) (k m)).zModMaskRightNeZeroOfMul F = ∑ m, k m * (Y m).zModMaskRightNeZeroOfMul F :=
  (product_submodules_eq_sum_product_submodules F _ fun m => value_ne_zero_node_gt_add (hY m) _).trans (sum_congr rfl fun m _ => mul_identity_product_submodules F (hY m) _)

include ha

theorem value_ne_zero_pattern : (a.recInlKroneckerTrace v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (arithmetic_action_identity_arithmetic_action (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem z_mod_bound_pattern : (a.recPlanarTensorFamilies v₀ fun x => (Y (c x)).zModMaskRightNeZeroOfMul F).zModMaskRightNeZeroOfMul F ≤ (a.recInlKroneckerTrace v₀ c Y).zModMaskRightNeZeroOfMul F := by
  refine s_bound_product_submodules F (a := a.recPlanarTensorFamilies v₀ fun x => (Y (c x)).zModMaskRightNeZeroOfMul F) ha v₀ c fun n k h => ?_
  have h0 := value_ne_zero_product_submodules (a := lab a v₀ c n k) h (product_submodules_ne_zero_pattern k hY)
  have hs := lab_gt_pattern a v₀ c Y n k
  have h1 := (MatrixTranslateIsSymmPhaseCases.z_mod_bound F hs h0).trans (lab_le_z_mod F _ _ _ (value_ne_zero_pattern v₀ c ha hY) (MatrixTranslateIsSymmPhaseCases.lam_ne_zero hs h0))
  rw [submatrix_identity_product_submodules F (a := lab a v₀ c n k) h (product_submodules_ne_zero_pattern k hY), product_submodules_eq_z_mod F k hY] at h1
  exact (lab_identity_symm F a v₀ c (fun m => (Y m).zModMaskRightNeZeroOfMul F) h).trans_le h1

theorem z_mod_le_rec_gt :
    (a.recInlKroneckerTrace v₀ c Y).zModMaskRightNeZeroOfMul F ≤ ((recGtPattern a v₀ c Y).recPlanarTensorFamilies (.inl v₀) fun x => (Y (c x)).zModMaskRightNeZeroOfMul F).zModMaskRightNeZeroOfMul F := by
  have hB : (recGtPattern a v₀ c Y).T ≠ 0 := by
    classical
    exact MatrixTranslateIsSymmPhaseCases.lam_ne_zero (inr_inl_univ ..) ha
  refine s_bound_product_submodules F (value_ne_zero_pattern v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := lab_gt_planar_tensor_families a v₀ c Y n k
  have h0 : (lab (recGtPattern a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    MatrixTranslateIsSymmPhaseCases.lam_ne_zero hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := MatrixTranslateIsSymmPhaseCases.z_mod_bound F hs h
  rw [submatrix_identity_product_submodules F h0 (product_submodules_ne_zero_pattern k hY), product_submodules_eq_z_mod F k hY] at h1
  exact (h1.trans_eq (lab_identity_symm F _ _ _ (fun m => (Y m).zModMaskRightNeZeroOfMul F) h0).symm).trans
    (lab_le_z_mod F ((recGtPattern a v₀ c Y).recPlanarTensorFamilies (.inl v₀) fun x => (Y (c x)).zModMaskRightNeZeroOfMul F) (.inl v₀) c hB h0)

omit ha hY in
theorem rec_gt_inl {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → EuclideanPlane) (g : a.X v₀ → ℝ) :
    ((a.recGt v₀ c q).recPlanarTensorFamilies (.inl v₀) g).MatrixTranslateIsSymmPhaseCases ((a.recPlanarTensorFamilies v₀ g).recGt v₀ c q) :=
  MatrixTranslateIsSymmPhaseCases.finite_range_bdd_above (a := (a.recGt v₀ c q).recPlanarTensorFamilies (.inl v₀) g) (b := (a.recPlanarTensorFamilies v₀ g).recGt v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((add_identity_triv ..).trans <| Eq.symm <| (inl_identity_fam_box (a.recPlanarTensorFamilies v₀ g) v₀ c q z).trans <| (add_identity_triv ..).trans <|
      congrArg (· + _) (inl_identity_fam_box a v₀ c q z).symm).le

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
