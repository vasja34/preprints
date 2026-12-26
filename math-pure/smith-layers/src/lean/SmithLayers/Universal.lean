module

public import SmithLayers.BasisChange

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

/-! A test in all additive groups detects the integral row module itself.
Keep every input coordinate, including unused ones. -/

variable {B D E F A : Type} {G : Type} [AddCommGroup G]

/-- Every row is an equation in the same abelian group. -/
def act [Fintype B] (M : Matrix E B ℤ) (x : B → G) : E → G :=
  fun e => ∑ b, M e b • x b

def evaluate [Fintype B] (x : B → G) : (B → ℤ) →+ G :=
  AddMonoidHom.mk' (fun y => ∑ b, y b • x b) (by
    intro a b
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib])

variable [Fintype B] [DecidableEq B]

theorem at_unit (x : B → G) (b : B) : evaluate x (Pi.single b 1) = x b := by
  change (∑ c, (Pi.single b (1 : ℤ) : B → ℤ) c • x c) = x b
  simp [Pi.single_apply]

theorem unit_expansion (x : B → ℤ) :
    ∑ b, x b • (Pi.single b (1 : ℤ) : B → ℤ) = x := by
  funext b
  simp [Finset.sum_apply, Pi.single_apply]

theorem eval_hom (f : (B → ℤ) →+ G) (M : Matrix E B ℤ) (e : E) :
    act M (fun b => f (Pi.single b 1)) e = f (M e) := by
  rw [← unit_expansion (M e), map_sum]
  simp only [act, map_zsmul]

omit [DecidableEq B] in
theorem act_integer (M : Matrix E B ℤ) (x : B → ℤ) : act M x = M.mulVec x := by
  funext e
  simp [act, Matrix.mulVec, dotProduct]

omit [DecidableEq B] in
theorem compose [Fintype E] (N : Matrix F E ℤ) (M : Matrix E B ℤ) (x : B → G) :
    act N (act M x) = act (N * M) x := arithmetic_action_identity_comm N M x

theorem identity (x : B → G) : act (1 : Matrix B B ℤ) x = x := arithmetic_action_eq_eval x

theorem diagonal (q : B → ℤ) (x : B → G) :
    act (Matrix.diagonal q) x = (fun b => q b • x b) := by
  funext b
  simp [act, Matrix.diagonal_apply]

omit [DecidableEq B] in
theorem act_zero (M : Matrix E B ℤ) : act M (0 : B → G) = 0 := by
  funext
  simp [act]

def rowModule (M : Matrix E B ℤ) := Submodule.span ℤ (Set.range fun e => M e)

theorem row_test (M : Matrix E B ℤ) (y : B → ℤ) :
    y ∈ rowModule M ↔ ∀ (G : Type) [AddCommGroup G] (x : B → G),
      act M x = 0 → evaluate x y = 0 := by
  constructor
  · intro hy G _ x h
    have a : rowModule M ≤ (evaluate x).toIntLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact congrFun h e
    exact a hy
  · intro s
    let H := rowModule M
    let f := H.mkQ.toAddMonoidHom
    have u : act M (fun b => f (Pi.single b 1)) = 0 := by
      funext e
      rw [eval_hom]
      exact (Submodule.Quotient.mk_eq_zero H).mpr (Submodule.subset_span ⟨e,rfl⟩)
    have v := s _ _ u
    rw [show evaluate (fun b => f (Pi.single b 1)) y = f y from
      eval_hom f (Matrix.of (fun _ : Unit => y)) ()] at v
    exact (Submodule.Quotient.mk_eq_zero H).mp v

variable [Fintype E] [Fintype F] [Fintype D] [DecidableEq D]

omit [DecidableEq B] [Fintype B] [Fintype E] in
theorem write_rows {M : Matrix E B ℤ} {N : Matrix F B ℤ}
    (h : ∀ e, M e ∈ rowModule N) : ∃ X : Matrix E F ℤ, X * N = M := by
  choose c w using fun e => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (h e)
  refine ⟨Matrix.of c, ?_⟩
  ext e b
  simpa [Matrix.mul_apply, Finset.sum_apply] using congrFun (w e) b

omit [Fintype E] in
theorem factor_test {M : Matrix E B ℤ} {N : Matrix F B ℤ}
    (h : ∀ (G : Type) [AddCommGroup G] (x : B → G), act N x = 0 → act M x = 0) :
    ∃ X : Matrix E F ℤ, X * N = M := by
  refine write_rows fun e => (row_test N (M e)).mpr ?_
  intro G _ x a
  exact congrFun (h G x a) e

/-- Integral changes on the unknowns and two genuine integral relations
between the equation rows. The row counts need not agree. -/
def Reform (M : Matrix E B ℤ) (N : Matrix F D ℤ) : Prop :=
  ∃ (V : Matrix B D ℤ) (W : Matrix D B ℤ) (X : Matrix F E ℤ) (Y : Matrix E F ℤ),
    V * W = 1 ∧ W * V = 1 ∧ X * (M * V) = N ∧ Y * N = M * V

theorem reform_diag (M : Matrix E B ℤ) (q : B → ℤ) :
    Reform M (Matrix.diagonal q) ↔ Presents M q := Iff.rfl

theorem left_of_tests {M : Matrix E B ℤ} (card : Fintype.card E = Fintype.card B)
    [DecidableEq E] (h : ∀ (G : Type) [AddCommGroup G] (x : B → G), act M x = 0 → x = 0) :
    ∃ W : Matrix B E ℤ, W * M = (1 : Matrix B B ℤ) ∧ M * W = 1 := by
  obtain ⟨W,w⟩ := factor_test (M := (1 : Matrix B B ℤ)) (N := M)
    (fun G _ x hx => (identity x).trans (h _ x hx))
  exact ⟨W,w,(Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq card.symm)).mp w⟩

end SmithLayers.Integral
