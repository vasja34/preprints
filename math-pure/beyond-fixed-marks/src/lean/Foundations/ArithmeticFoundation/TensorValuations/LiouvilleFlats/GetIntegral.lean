-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.Restrict
import ArithmeticFoundation.TensorValuations.LiouvilleFlats.Liouville

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

def flatGetIntegral : Set Flat := {G | G.MemUnivCondition ∧ G.IsPositivelyHomogeneous}

theorem integral_bound_valuation_filter_condition (F : Flat) (hF : F ∈ flatGetIntegral) (L : List (LabelledTensor EuclideanPlane)) (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : WeierstrassCurveSubmodule → Λ) (π : EuclideanPlane → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanSpaceSingle l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : LabelledTensor EuclideanPlane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCardLabelledTensor ≤ N →
        (∀ G ∈ flatGetIntegral, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          MemExpCondition MemConstMaxMaxData.memUniv (push e (cutAndInteriorCoordinates (Fin w))) (tensorKroneckerProduct (tensorPower ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (labelledTensor b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : LabelledTensor EuclideanPlane := labelledTensor (fun _ : Unit → Unit => (1 : ℚ)) fun _ => 0
  have honeImpl : one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem : ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball : ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have : Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hLamBoundBound, hB, h⟩ := Liouville.integral_bound_liouville F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) honeImpl hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, hLamBoundBound, hB, fun x N v hx h0 hy hN hn hvImpl =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => hvImpl G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i

theorem mul_le_s (F : Flat) (hF : F ∈ flatGetIntegral) (L : List (LabelledTensor EuclideanPlane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) : ∃ C : ℝ, ∀ (x : LabelledTensor EuclideanPlane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCardLabelledTensor ≤ N →
      (∀ G ∈ flatGetIntegral, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.AtTopExpCondition x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hLamBoundBound, hB, H1⟩ := integral_bound_valuation_filter_condition F hF L δ (κ / 3) hL hδ (by positivity)
  refine ⟨10 * B + 1, fun x N v s H hx h0 hy hN hn hvImpl ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', hvalImpl⟩ := H1 x N v hx h0 hy hN hn hvImpl
  have hValueNonnegGetIntegral : (1 : ℝ) ≤ ϱ := by exact_mod_cast hLamBoundBound
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ / 3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.d_eq_dist]; exact hπ _ (hy u)
  have hε : 0 < min (κ / 3) 1 := by positivity
  have a2 := (TensorValuation.AtTopExpCondition.push (π ∘ x.y) (y := pos) a1).finrank_eq_submodule (hx.push _) hLamBoundBound hε
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX : ∑ _p : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have hNeInProof : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1 : Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ * x.logCardLabelledTensor := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => hNeInProof u, LabelledTensor.logCardLabelledTensor]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ : ℝ)]
    exact mul_le_mul hB hn x.univ_mem_univ.value_nonneg_labelled_tensor hB0
  have hc : 10 * (B * N) ≤ ϱ * ((10 * B + 1) * N) - min (κ / 3) 1 := by
    have h1 : 0 ≤ (10 * B + 1) * N := by positivity
    nlinarith [min_le_right (κ / 3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2 : min (κ / 3) 1 ≤ ϱ * (κ / 3 * N) := by
    have h3 : κ / 3 * 1 ≤ κ / 3 * N := by gcongr
    nlinarith [min_le_left (κ / 3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le hValueNonnegGetIntegral)
  linarith

theorem FlatConditionFlatAndLiouvilleCertificate.flat_condition (h : FlatConditionMemUnivCondition) : Nonempty LiouvilleFlatCertificate := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.ideal_identity_flat_hg
  have hK : IsClosed flatGetIntegral := (is_closed_flat _).inter is_closed_flat_flat_hg
  obtain ⟨F, hF, hminImpl⟩ := g_eq_f hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨flatGetIntegral, hK, fun _ hG => hG.2, F, hF, hminImpl, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := mul_le_s F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS hvImpl ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := LabelledTensor.SupportBoxLogCardLE.algebraic_closure_le_pow (T := x.T) (y := x.y) hn
  have := hC (labelledTensor (fun z : ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z => hx _) (hE.1.finrank_bound.lam_ne_zero h0) hy hN
    (by simpa [LabelledTensor.logCardLabelledTensor] using hA) (fun G hG hl => (hvImpl G hG hl).trans_eq (G.congr hE x.y))
    ((ha.max_in_proof_restrict hx hS (half_pos hκ)).restrict_impl A)
  nlinarith

end ArithmeticProofFramework
