module

public import SmithLayers.Changes

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {P U E B D F : Type} [Fintype P] [Fintype U] [Fintype E] [Fintype B]
  [Fintype D] [Fintype F] [DecidableEq P] [DecidableEq U] [DecidableEq B] [DecidableEq D]
  {G : Type} [AddCommGroup G]

/-- Adjoin identity pivots and free unknowns, retaining every original coordinate. -/
def pad (P U : Type) [DecidableEq P] (M : Matrix E B ℤ) :
    Matrix (P ⊕ E) (P ⊕ U ⊕ B) ℤ :=
  Matrix.fromCols (Matrix.fromRows 1 0) (Matrix.fromCols 0 (Matrix.fromRows 0 M))

abbrev finalPart (x : P ⊕ U ⊕ B → G) := fun b => x (.inr (.inr b))

def padded (P U : Type) (q : B → ℤ) : P ⊕ U ⊕ B → ℤ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) q)

omit [Fintype E] [DecidableEq U] [DecidableEq B] in
theorem pad_act (M : Matrix E B ℤ) (x : P ⊕ U ⊕ B → G) :
    act (pad P U M) x = Sum.elim (fun p => x (.inl p)) (act M (finalPart x)) := by
  funext i
  cases i <;> simp [act, pad, finalPart, Fintype.sum_sum_type, Matrix.one_apply]

omit [Fintype E] [DecidableEq U] [DecidableEq B] in
theorem pad_test (M : Matrix E B ℤ) (x : P ⊕ U ⊕ B → G) :
    act (pad P U M) x = 0 ↔ (∀ i : P, x (.inl i) = 0) ∧ act M (finalPart x) = 0 := by
  rw [pad_act]
  exact ⟨fun h => ⟨fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩,
    fun ⟨h,k⟩ => funext (Sum.rec h fun i => congrFun k i)⟩

def onLast (P U : Type) (W : Matrix D B ℤ)
    (G : Type) [AddCommGroup G] (x : P ⊕ U ⊕ B → G) : P ⊕ U ⊕ D → G :=
  Sum.elim (fun p => x (.inl p)) (Sum.elim (fun i => x (.inr (.inl i))) (act W (finalPart x)))

omit [Fintype P] [Fintype U] [Fintype D] [DecidableEq P] [DecidableEq U]
    [DecidableEq B] [DecidableEq D] in
theorem on_last_natural (P U : Type) (W : Matrix D B ℤ) :
    Natural (onLast P U W) := by
  intro G H _ _ u x y
  rcases y with i|i|b
  · rfl
  · rfl
  · simp [onLast, finalPart, act, map_sum]

omit [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U] [DecidableEq D] in
theorem on_last_inverse {V : Matrix B D ℤ} {W : Matrix D B ℤ} (v : V * W = 1)
    (x : P ⊕ U ⊕ B → G) : onLast P U V G (onLast P U W G x) = x := by
  funext i
  rcases i with p|u|b
  · rfl
  · rfl
  change act V (act W (finalPart x)) b = _
  rw [compose,v,identity]

theorem Reform.pad (P U : Type) [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    {M : Matrix E B ℤ} {N : Matrix F D ℤ} (a : Reform M N) :
    Reform (Integral.pad P U M) (Integral.pad P U N) := by
  obtain ⟨V,W,X,Y,v,w,l,r⟩ := a
  apply (on_last_natural P U W).reform
  · exact Function.bijective_iff_has_inverse.mpr ⟨onLast P U V ℤ, on_last_inverse v, on_last_inverse w⟩
  intro G _ x
  rw [pad_test, pad_test]
  change (_ ∧ act M (finalPart x) = 0) ↔
    (_ ∧ act N (act W (finalPart x)) = 0)
  apply and_congr Iff.rfl
  constructor
  · intro t
    rw [← l, ← Matrix.mul_assoc, ← compose, ← compose, compose V W, v, identity, t, act_zero]
  intro t
  have e := congrArg (act Y) t
  rw [compose Y, r, ← compose M V, compose V W, v, identity, act_zero] at e
  exact e

theorem pad_diagonal (P U : Type) [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]
    (q : B → ℤ) :
    Reform (pad P U (Matrix.diagonal q)) (Matrix.diagonal (padded P U q)) := by
  refine Reform.test ?_
  intro G _ x
  rw [pad_test, diagonal, diagonal]
  simp [funext_iff, Sum.forall, padded, finalPart]

end SmithLayers.Integral
