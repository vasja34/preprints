module

public import SmithLayers.DividedRank

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Measure Matrix
variable {B E : Type} [Fintype B] (p : Nat.Primes) (M : Matrix E B ℤ)
open ArithmeticProofFramework
variable {P D F : Type} [Fintype D] (L : Matrix F D ℤ)

/-- Solving the unit pivots gives a change of variables and an output
coordinate change that preserve exactly the original equations. -/
def Cleared (P : Type) (k : ℕ) : Prop :=
  ∃ (e : (B → ZMod k) ≃ ((P → ZMod k) × (D → ZMod k)))
    (f : (E → ZMod k) ≃ ((P → ZMod k) × (F → ZMod k))),
      f 0 = 0 ∧ ∀ x, f (act M x) = ((e x).1,act ((p.val : ℤ) • L) (e x).2)

theorem cleared_count (k : ℕ) (a : Cleared p M L P k) :
    Nat.card (Fix k M) = Nat.card (Fix k ((p.val : ℤ) • L)) := by
  obtain ⟨e,f,z,h⟩ := a
  let N := (p.val : ℤ) • L
  have t (x : B → ZMod k) : x ∈ Fix k M ↔ (e x).1 = 0 ∧ (e x).2 ∈ Fix k N := by
    change act M x = 0 ↔ (e x).1 = 0 ∧ act N (e x).2 = 0
    rw [← f.injective.eq_iff,z,h,Prod.mk_eq_zero]
  refine Nat.card_congr ⟨fun x => ⟨(e x.val).2,((t _).mp x.property).2⟩,
    fun y => ⟨e.symm (0,y.val),(t _).mpr (by rw [e.apply_symm_apply];exact ⟨rfl,y.property⟩)⟩,?_,?_⟩
  · intro x
    exact Subtype.ext (e.injective ((e.apply_symm_apply _).trans
      (Prod.ext ((t _).mp x.property).1.symm rfl)))
  intro y
  exact Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (0,y.val)))

theorem counting :
    Nat.card (Fix (p.val^2) M) * Nat.card (beta p M).range =
      Nat.card (Fix p.val M) * Nat.card (Fix p.val M) := by
  have a := (projection p M).ker.card_mul_index
  have b := (beta p M).ker.card_mul_index
  rw [AddSubgroup.index_ker,exact_lift,← Nat.card_congr
    (Equiv.ofBijective _ (insertion_bijective p M))] at a
  rw [AddSubgroup.index_ker] at b
  rw [← a,mul_assoc,b]

theorem unit_clear [Fintype E] [Fintype F] [DecidableEq B] [DecidableEq D]
    {q : B → ℤ} (s : Smith M q) (a : Cleared p M L P p.val) (b : Cleared p M L P (p.val^2)) :
    (intMatrixCast (ZMod p.val) L).rank =
      (Finset.univ.filter (fun x => padicValInt p.val (q x) = 1)).card := by
  apply Nat.pow_right_injective p.2.two_le
  dsimp only
  rw [← divided_rank p L, ← beta_range p M s]
  have u := counting p M
  rw [cleared_count p M L _ a,cleared_count p M L _ b] at u
  have l : 0 < Nat.card (Fix (p.val^2) ((p.val : ℤ) • L)) := by
    rw [fix_count]
    exact pow_pos p.2.pos _
  exact Nat.eq_of_mul_eq_mul_left l ((counting p _).trans u.symm)

end SmithLayers.Controls
