-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

lemma iff_statement_eq_proof_type_ne_none_iff {J N T V : Type} (nm : J → Option N) (natDegreeEqQ : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {toPArithmeticAction : J → F} {tg : J → T} {polynomialMvPolynomialElimCenterInvariant : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → toPArithmeticAction i = adjoinEqTop (natDegreeEqQ i))
    (eqnCutSubIff : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (natDegreeEqQ i ↔ natDegreeEqQ k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (natDegreeEqQ k ↔ ¬ natDegreeEqQ i))
    (hvalImpl : ∀ i n, nm i = some n → ¬ natDegreeEqQ i → polynomialMvPolynomialElimCenterInvariant i = val n) :
    InlIdentityInlCondition ac toPArithmeticAction tg polynomialMvPolynomialElimCenterInvariant ↔ ∀ i n, nm i = some n → natDegreeEqQ i → polynomialMvPolynomialElimCenterInvariant i = val n := by
  have statement_eq_proof_type : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [eqnCutSubIff i n hi, eqnCutSubIff k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, evalFderiv, e, r, v, -⟩ := h i (act i n hi)
    have hj := statement_eq_proof_type i j n hi evalFderiv e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (hvalImpl j n hj fun valuationEqMatrix => r (propext_exacts_eq (iff_of_true li valuationEqMatrix)))
  · intro h i algebraicIndependentElim
    have all : ∀ k n, nm k = some n → polynomialMvPolynomialElimCenterInvariant k = val n := fun k n hk => by
      by_cases prodEqZero : natDegreeEqQ k
      exacts [h k n hk prodEqZero, hvalImpl k n hk prodEqZero]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 algebraicIndependentElim)
    obtain ⟨j, hj, valuationEqMatrix⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [eqnCutSubIff i n hi, eqnCutSubIff j n hj], ?_, by rw [all i n hi, all j n hj], fun k ackBoundElimCenterInvariant e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : natDegreeEqQ i <;> simp [valuationEqMatrix, li]
    · have hk := statement_eq_proof_type i k n hi ackBoundElimCenterInvariant e
      by_cases prodEqZero : natDegreeEqQ k ↔ natDegreeEqQ i
      · exact .inl (huniq k i n hk hi prodEqZero)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma true_and_eq_iff_gt {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    existsMatrixFull (fun _ => 1) ν v (ν j) = v j := by
  simp only [existsMatrixFull, true_and, hν.eq_iff, sum_identity_bool]

lemma MatrixSubmoduleSrcData.injective_in_proof_elim_center_invariant (𝓛 : MatrixSubmoduleSrcData) : 𝓛.encodeBoundMaskedFourVertexModel.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛}

lemma src_iff_elim_center_invariant (hp : p.SubringLamCondition) {n : 𝓛.MatrixCenterInvariant} {c : Fin (𝓛.H + 1)} :
    p.matrixSubmoduleSubmodule n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold matrixSubmoduleSubmodule
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma center_invariant_iff_inl (hp : p.SubringLamCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule) (c : Fin (𝓛.H + 1)) :
    normedFieldEqNorm (p.centerInvariant o) = c ↔ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [centerInvariant, hd, Option.elim_some, k_identity (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure InjCenterInvariantInjectiveIsLeft (p : ShapeKindData 𝓛) : Prop where
  inj : (𝓛.ψ p.centerInvariant).Injective
  cell : ∀ o g q, 𝓛.ψ p.centerInvariant o = (g, .inl q) → p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some q.1

lemma center_invariant_ne_none_iff_exists (hp : p.SubringLamCondition) (hψ : 𝓛.InjectiveInlCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.InjCenterInvariantInjectiveIsLeft := by
  obtain ⟨h1, h2⟩ := hψ p.centerInvariant (fun c => by simpa only [center_invariant_iff_inl hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(center_invariant_iff_inl hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (center_invariant_iff_inl hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : BinaryVector 𝓛.T} {n : 𝓛.MatrixCenterInvariant}

lemma inl_eq_src {s : 𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer} : p.submoduleGetLeftBind c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma inr_iff_center_invariant_elim_center_invariant (hψ : p.InjCenterInvariantInjectiveIsLeft) {q : Fin 𝓛.π} : p.submoduleGetLeftBind c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [submoduleGetLeftBind, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma inr_iff_center_invariant (hψ : p.InjCenterInvariantInjectiveIsLeft) {r : Fin 𝓛.ratFuncSubmodule} : p.submoduleGetLeftBind c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inr r) ∧ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [submoduleGetLeftBind, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma inr_iff_elim_center_invariant {u : Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixValFrameCellsData} : p.submoduleGetLeftBind c g (.inr (.inr (.inr u))) = some n ↔
    p.matrixSubmoduleSubmodule (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [submoduleGetLeftBind, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def elimCenterInvariant (p : ShapeKindData 𝓛) (n : 𝓛.MatrixCenterInvariant) : BinaryVector 𝓛.T × 𝓛.ValuationSubringValuationCondition :=
  n.2.elim (fun q => ((𝓛.ψ p.centerInvariant (n.1, q)).1, .inr ((𝓛.ψ p.centerInvariant (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma not_is_left : ¬ (p.elimCenterInvariant n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [elimCenterInvariant]

lemma iff_cell (hψ : p.InjCenterInvariantInjectiveIsLeft) {i : BinaryVector 𝓛.T × 𝓛.ValuationSubringValuationCondition} (hi : ¬ i.2.isLeft) :
    p.submoduleGetLeftBind c i.1 i.2 = some n ↔ i = p.elimCenterInvariant n ∧ p.matrixSubmoduleSubmodule n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (inr_iff_center_invariant_elim_center_invariant hψ).1 h
      exact ⟨by simp [elimCenterInvariant, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (inr_iff_center_invariant hψ).1 h
      exact ⟨by simp [elimCenterInvariant, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := inr_iff_elim_center_invariant.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.centerInvariant (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [elimCenterInvariant, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (inr_iff_center_invariant_elim_center_invariant hψ).2 ⟨_, ho, rfl⟩
      · exact (inr_iff_center_invariant hψ).2 ⟨_, ho, hc, rfl⟩
    · exact inr_iff_elim_center_invariant.2 ⟨hc, rfl⟩

lemma i_eq_k (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (i k : BinaryVector 𝓛.T × 𝓛.ValuationSubringValuationCondition) (hi : p.submoduleGetLeftBind c i.1 i.2 = some n)
    (hk : p.submoduleGetLeftBind c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((iff_cell hψ li).1 hi).1.trans ((iff_cell hψ (mt e.2 li)).1 hk).1.symm

lemma is_left_identity_elim_center_invariant (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (i : BinaryVector 𝓛.T × 𝓛.ValuationSubringValuationCondition) (hi : p.submoduleGetLeftBind c i.1 i.2 = some n) :
    ∃ k : BinaryVector 𝓛.T × 𝓛.ValuationSubringValuationCondition, p.submoduleGetLeftBind c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.elimCenterInvariant n, (iff_cell hψ not_is_left).2 ⟨rfl, (src_iff_elim_center_invariant hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false not_is_left (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (src_iff_elim_center_invariant hp).1 ((iff_cell hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound
