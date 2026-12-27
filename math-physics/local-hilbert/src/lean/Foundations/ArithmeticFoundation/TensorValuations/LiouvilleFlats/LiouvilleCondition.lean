-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.CutAndInteriorCoordinatesLe
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.EuclideanSpaceSingle

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace Liouville

theorem dist_le_pos {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : WeierstrassCurveSubmodule → Λ) (π : EuclideanPlane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = euclideanSpaceSingle l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, htsImpl, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : EuclideanPlane) 1) hκ
  set S : Finset EuclideanPlane := ht.toFinset ∪ univ.image euclideanSpaceSingle
  let e : WeierstrassCurveSubmodule → S := fun l => ⟨euclideanSpaceSingle l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have valuationAlgebraMapConvexHullLeSum : ∀ p : EuclideanPlane, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : EuclideanPlane)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (htsImpl hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using valuationAlgebraMapConvexHullLeSum
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem injective_in_proof_euclidean_space_single : Function.Injective euclideanSpaceSingle := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : EuclideanPlane => p 0) h
  have h1 := congrArg (fun p : EuclideanPlane => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [euclideanSpaceSingle]

theorem dist_identity_liouville_condition (b c : Bool) : dist (euclideanSpaceSingle (0, b)) (euclideanSpaceSingle (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [euclideanSpaceSingle, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → EuclideanPlane} {e : WeierstrassCurveSubmodule → Λ}

def LiouvilleCondition (e : WeierstrassCurveSubmodule → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem injective_zero_ne_one (he : ∀ l, pos (e l) = euclideanSpaceSingle l) (b c : Bool) : LiouvilleCondition e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => injective_in_proof_euclidean_space_single (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem sum_le_mul_liouville_condition (he : ∀ l, pos (e l) = euclideanSpaceSingle l) (f : TensorValuation Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, LiouvilleCondition e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.value_nonneg_comap_submodule ..) (h _ _ (injective_zero_ne_one he b c)) 2
    rwa [mul_pow, he, he, dist_identity_liouville_condition, mul_comm] at h1
  have hq := f.dist_bound_mul_mem_of_real (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.or_comm_eq (e (1, true)) (e (0, false)), f.or_comm_eq (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem polynomial_le_log_liouville_condition (f : TensorValuation Λ) (e : WeierstrassCurveSubmodule → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (labelledTensor (cutAndInteriorCoordinates Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : IsRationalTensorRestriction (cutAndInteriorCoordinates Q) (logIdentity (fun (i : Fin 2) b => ((i, !b) : WeierstrassCurveSubmodule)) fun _ => Q) :=
    IsRationalTensorRestriction.sub' (fun _ x _ => x) fun _ => by simp [cutAndInteriorCoordinates, logIdentity]
  refine (f.finrank_bound h e).trans_eq ?_
  rw [f.log_identity, sum_mul]
  rfl

theorem dist_bound_liouville_condition (F : Flat) {ι : Type} (l : ι → LabelledTensor EuclideanPlane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (sideLiouville : ∀ i, 4 * (κ * (l i).logCardLabelledTensor) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane) (e : WeierstrassCurveSubmodule → Λ)
      (π : EuclideanPlane → Λ), (∀ l, pos (e l) = euclideanSpaceSingle l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : LabelledTensor EuclideanPlane) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.logCardLabelledTensor ≤ N →
        (∀ G : Flat, G.MemUnivCondition → G.IsPositivelyHomogeneous → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : TensorValuation Λ, f.MemUnivCondition → (∀ p q, LiouvilleCondition e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (labelledTensor (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (labelledTensor (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (labelledTensor x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hretImpl⟩ := pos_bound κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN hvImpl f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := hretImpl Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : LabelledTensor EuclideanPlane) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.logCardLabelledTensor ≤ M →
      G.val z ≤ f.val (labelledTensor z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.univ_mem_univ.mono hM
    have a := hle (labelledTensor z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.log_bound_add_le_add (x := labelledTensor z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.d_eq_dist, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (labelledTensor z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have subgroupLiouvilleCondition : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (labelledTensor (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).logCardLabelledTensor :=
      F.log_bound_add_le_add (l i).univ_mem_univ (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.d_eq_dist]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, sideLiouville i]
  linarith [hvImpl G hG hG' subgroupLiouvilleCondition, below x N hx hN]

end Liouville

end ArithmeticProofFramework
