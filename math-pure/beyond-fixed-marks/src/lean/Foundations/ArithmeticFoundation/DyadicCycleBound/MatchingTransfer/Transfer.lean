-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ValElim
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.FibreNofun
import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.EncardBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]

abbrev InlTransfer (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def traceLePowTransfer {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def FlipClosedCondition (D i : ℕ) (p : AddMonoidAlgebraData) (x x' w s q C : ℕ) : Prop := ∀ (J submoduleSubmonoidEnd : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card submoduleSubmonoidEnd ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ IsOpenIsConnectedCondition : ((J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × AddSubgroupInProof x' w) ⊕ (J × InlTransfer x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → SubmoduleAddMonoidAlgebraFrame,
  HasSubmoduleBound (C * N * (s + w)) IsOpenIsConnectedCondition ∧ (∀ z, CoeffSupportCondition i (i + 1) (IsOpenIsConnectedCondition z) ∧ idealEqLog D (IsOpenIsConnectedCondition z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ submoduleSubmonoidEnd) → F, RangeRenaming (fun j k => c (j, k)) →
    FilterExpConditionFibreNofun D i p (2 * N) (N * (x * w)) (fun z : J × AddSubgroupInProof x' w → F => adjoinEqTop (∀ a b, InlInrCondition (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * prImpl y) (fun _ y => traceLePowTransfer y) ∧
    (∀ z y, IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * prImpl y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * traceLePowTransfer y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * prImpl y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × InlTransfer x → F, CutOutInWeightImpl (fun r : J × AddSubgroupInProof x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * prImpl y)

private def mapDomainTransfer (R : Type) : HeightTransferImpl.SubmoduleMatchingTransfer (Bool ⊕ R) ≃ (Bool × Bool) ⊕ HeightTransferImpl.SubmoduleMatchingTransfer R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma height_transfer_transfer {submoduleSubmonoidEnd : Type} [Fintype submoduleSubmonoidEnd] {x k τ C w : ℕ} (h1 : card submoduleSubmonoidEnd ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransferImpl.MatrixSubmoduleSrcData submoduleSubmonoidEnd (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (mapDomainTransfer _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma card_bound_transfer {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (w1Impl : C + 99 * τ ≤ w) :
    card (InlTransfer x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (HeightTransferImpl.SubmoduleSlotsIdle (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransferImpl.SubmoduleMatchingTransfer (Bool ⊕ Fin (2 * x + 1)) × HeightTransferImpl.BtImpl (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransferImpl.SubmoduleBtImpl (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransferImpl.SubmoduleBtImpl (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have b1_impl : card (HeightTransferImpl.SubmoduleBtImpl (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have b2_impl : card (InlTransfer x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have b3_impl : card (HeightTransferImpl.SubmoduleMatchingTransfer (Bool ⊕ Fin (2 * x + 1)) × HeightTransferImpl.BtImpl (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have b4_impl : k + 1 + card (HeightTransferImpl.SubmoduleSlotsIdle (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have point_submodule_le_pow : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have phiInProof := Nat.mul_le_mul_left (50 * a) b4_impl
  have phiTransfer := Nat.mul_le_mul_right ((x + 1) * w) a1
  have aclInProof := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have reindexFromBlocks : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, reindexFromBlocks]
  constructor <;> linarith

private lemma add_bound_transfer {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : AddMonoidAlgebraData) (x' w s : ℕ), x' ≤ x →
    AddSubgroupSubmoduleCondition D i p x x' w s → FlipClosedCondition D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ HeightTransferImpl.heightTransfer M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, BallEncardCondition, BallSigCondition, BallDifferentiableOnCondition⟩ J submoduleSubmonoidEnd _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have w1Impl : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (AddSubgroupInProof x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := height_transfer_transfer (x := x) h3 h4 (by omega) w1Impl
  obtain ⟨g₀, hg₀⟩ := hM ▸ card_lt_mul (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : HeightTransferImpl.SubmoduleMaskElimMaskData D i p ((x + 1) * w) A := ⟨fun b a θ y h => (BallEncardCondition b a θ y h).1, fun b a θ y h => (BallEncardCondition b a θ y h).2,
    BallSigCondition, fun a => (BallDifferentiableOnCondition a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := card_bound_transfer (s := s) hL h4 a1 hC w1Impl
  refine ⟨E.isOpenIsConnectedCondition g M A, submodule_in_proof_arg_comp (HeightTransferImpl.submodule_card_encard_bound E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (HeightTransferImpl.add_le_card_encard_bound E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c hvImpl => ?_⟩
  obtain ⟨μ, hμ⟩ := HeightTransferImpl.exists_grind hvImpl
  refine ⟨(HeightTransferImpl.elim_identity_encard_bound E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), HeightTransferImpl.inl_le_encard_bound E g M hk hn host hμ,
    HeightTransferImpl.elim_ne_inl E g M hk hn host hμ, fun α => (HeightTransferImpl.cut_out_in_weight_gt_inl_encard_bound E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := add_bound_transfer hq hx (hμ.comap_identity_le_inl (g := g) (D := M) E.e₄ E.e₅ (HeightTransferImpl.finrankIdentityGrindRole g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.mv_polynomial_le_finrank hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end ArithmeticProofFramework.DyadicCycleBound
