-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.PreorderMatrixRowFromRowsData
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.FromColsFromRows
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.DirectSumSubmodules

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.PreorderOrderTopTheory

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : PreorderMatrixRowFromRowsData R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def MatrixAttributeFromColsData.lengthInProof (w : MatrixAttributeFromColsData R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem MatrixAttributeFromColsData.rel_identity_le_of_mul_le_mul_left {w w' : MatrixAttributeFromColsData R T ι} (h : w.val (submoduleGeneralPosition R) ≤ w'.val (submoduleGeneralPosition R)) : w.lengthInProof r ≤ w'.lengthInProof r := by
  obtain ⟨y, hy⟩ := ncard_eq_algebra_map w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := arithmetic_action_iff_from_cols_from_rows.1 (h (arithmetic_action_iff_from_cols_from_rows.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (arithmetic_action_eq_zero y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.elim_bound_preorder_matrix_row_from_rows_data hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def linearIndependentEqInl : SubmoduleSystem.{0} R :=
  SubmoduleSystem.subringLinearMap (GeneralPositionImpl R T) (fun ι => Set.range (MatrixAttributeFromColsData.val (submoduleGeneralPosition R) : MatrixAttributeFromColsData R T ι → _)) (range_in_proof_from_cols_from_rows top_identity_general_position)

def lengthInProof (A : (linearIndependentEqInl R T).Sub ι) : ℝ := A.2.choose.lengthInProof r

theorem len_eq_impl (A : (linearIndependentEqInl R T).Sub ι) (w : MatrixAttributeFromColsData R T ι) (h : w.val (submoduleGeneralPosition R) = A.1) : lengthInProof r A = w.lengthInProof r :=
  le_antisymm (MatrixAttributeFromColsData.rel_identity_le_of_mul_le_mul_left r (A.2.choose_spec.trans h.symm).le) (MatrixAttributeFromColsData.rel_identity_le_of_mul_le_mul_left r (A.2.choose_spec.trans h.symm).ge)

theorem mono_le_trans_len_eq : ValuationSubringMvPolynomial (M := linearIndependentEqInl R T) (lengthInProof r) where
  mono {_ _ A B} h := MatrixAttributeFromColsData.rel_identity_le_of_mul_le_mul_left r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  matrixSubLenEq t A := by
    obtain ⟨w, hw⟩ := A.2
    have hkerImpl : MatrixAttributeFromColsData.val (submoduleGeneralPosition R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ SubmoduleSystem.Sub.comap t ⊥).1 := by
      rw [SubmoduleSystem.Sub.sub_matrix_eq, SubmoduleSystem.Sub.comap_submodule_eq_comap, SubmoduleSystem.Sub.coe_bot, ← hw]
      exact (comap_eq_from_rows w.a w.k w.p t).symm
    have himImpl : MatrixAttributeFromColsData.val (submoduleGeneralPosition R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [SubmoduleSystem.Sub.coe_map_subspace, ← hw]
      exact (aeval_identity_from_cols_from_rows w.a w.k w.p t).symm
    rw [len_eq_impl r A w hw, len_eq_impl r _ _ hkerImpl, len_eq_impl r _ _ himImpl]
    simp only [MatrixAttributeFromColsData.lengthInProof, r.from_rows_identity_preorder_matrix_row_from_rows_data]
    ring

variable (R) in
def subRoleTag (t : T) : (linearIndependentEqInl R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem iff_sup_univ_eq_i_sup {t : T} {x : Unit → GeneralPositionImpl R T} : x ∈ (subRoleTag R t).1 ↔ x () ∈ submoduleGeneralPosition R t := by
  refine arithmetic_action_iff_from_cols_from_rows.trans ⟨?_, fun h => ⟨x, fun _ => h, arithmetic_action_eq_zero _, arithmetic_action_eq_eval _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [arithmetic_action_eq_eval]
  exact hy ()

theorem monotone_in_proof_len_eq : Monotone (subRoleTag R : T → _) := fun _ _ h _ hx => iff_sup_univ_eq_i_sup.2 (monotone_submodule_general_position h (iff_sup_univ_eq_i_sup.1 hx))

theorem top_identity_len_eq : subRoleTag R (⊤ : T) = ⊤ := top_unique fun _ _ => iff_sup_univ_eq_i_sup.2 (top_identity_general_position (R := R) (T := T) ▸ trivial)

theorem univ_identity_len_eq (a : ι → T) (t : Matrix κ ι R) :
    lengthInProof r (Finset.univ.sup fun i => SubmoduleSystem.Sub.columnImage (fun k => t k i) (subRoleTag R (a i))) = r.N a t := by
  rw [len_eq_impl r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [MatrixAttributeFromColsData.lengthInProof, r.from_rows_identity, r.zero, sub_zero]
  · rw [SubmoduleSystem.Sub.sup_identity_order_on_submodules, Finset.sup_univ_eq_iSup]
    refine (matrix_eq_linear_map_from_cols_from_rows a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [SubmoduleSystem.Sub.scalar_column_image_iff, iff_sup_univ_eq_i_sup, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem rel_identity_len_eq {M : FiniteMassSubmoduleSystem.{0} R} (A : ι → M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem PreorderMatrixRowFromRowsData.surjective_eq_rel : ∃ (M : FiniteMassSubmoduleSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) = r.N a t := by
  have h := mono_le_trans_len_eq r
  obtain ⟨N, φ, hφ⟩ := (MeasuredSubmoduleSystem.subringLinearMap (linearIndependentEqInl R T) _ h.tow_gt).algebraic_independent_le_card
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (linearIndependentEqInl R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (lengthInProof r A) := by
    intro ι _ A
    rw [← φ.app_eq_bot, hφ]
    simp only [inf_bot_eq, h.number_field_eq_one, sub_zero]
  have hfin : N.rel (⊤ : N.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_eq_top, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (subRoleTag R t), fun _ _ e => φ.mono (monotone_in_proof_len_eq e), ?_, fun a t => ?_⟩
  · simp only [top_identity_len_eq, φ.app_eq_top]
  · rw [rel_identity_len_eq, ← univ_identity_len_eq, ← ENNReal.toReal_ofReal (r := lengthInProof r _) (h.number_field_eq_one.ge.trans (h.mono bot_le)), ← hlen,
      φ.app_eq_sup]
    simp only [φ.app_column_image]

end ArithmeticProofFramework.PreorderOrderTopTheory
