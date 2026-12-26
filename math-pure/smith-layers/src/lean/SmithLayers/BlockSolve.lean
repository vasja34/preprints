module

public import SmithLayers.UnitSlots

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral Matrix
open scoped Classical
variable {B E : Type} [Fintype B] [DecidableEq B] (p : Nat.Primes) (q : B → ℤ) (s : ℕ)

def residual : Matrix (LeftOut p q s) (LeftAt p q) ℤ :=
  Matrix.of fun r c => match r.val with
    | .inl i => if i.val = c.val then (q i.val)/(p.val : ℤ) else 0
    | .inr _ => 0

theorem on_block (x : B → AtTwo p) :
    act (block q s) x = Sum.elim (fun i => q i.val • x i.val) (fun _ => 0) := by
  rw [block,← compose,Integral.diagonal]
  funext i
  rcases i with i|i <;> simp [act,selectRows]

theorem on_remaining (x : B → AtTwo p) (i : Active q) (d : ¬pivoting p (q i.val)) :
    act ((p.val : ℤ) • residual p q s) (fun b => x b.val) ⟨.inl i,d⟩ = q i.val • x i.val := by
  let b : LeftAt p q := ⟨i.val,d⟩
  have e (j : LeftAt p q) : ((p.val : ℤ) • residual p q s) ⟨.inl i,d⟩ j =
      if b = j then q i.val else 0 := by
    have u : (p.val : ℤ) ∣ q i.val := not_not.mp d
    simp only [Matrix.smul_apply, residual, of_apply, zsmul_eq_mul,Int.cast_id,
      Subtype.ext_iff, b,mul_ite,mul_zero,Int.mul_ediv_cancel' u]
  simp [act,e,b]

theorem block_solved (a : ∀ i, 0 ≤ q i) :
    solved p (block q s) (residual p q s) (UnitsAt p q) := by
  refine ⟨inputAt p q a,outputAt p q s,fun x => ?_⟩
  rw [on_block]
  apply Prod.ext
  · funext i
    change q i.val • x i.val = (q i.val : AtTwo p) * x i.val
    rw [zsmul_eq_mul]
  funext r
  rcases r with ⟨i|i,h⟩
  · exact (on_remaining p q s x i h).symm
  change (0 : AtTwo p) = act ((p.val : ℤ) • residual p q s)
    (fun b => x b.val) ⟨.inr i,h⟩
  simp [act,residual]

end SmithLayers.Controls
