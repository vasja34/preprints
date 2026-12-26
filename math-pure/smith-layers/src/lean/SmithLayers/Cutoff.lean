module

public import SmithLayers.Sharp
public import SmithLayers.Little

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

open SmithLayers.Tensor

variable {D : Data} (h : Arithmetic D)

theorem order54 : padicValInt three.val 54 = 3 := by
  have : Fact three.val.Prime := ⟨three.property⟩
  rw [show (54:ℤ) = (three.val:ℤ)^3 * (↑(2:ℕ) : ℤ) by decide,
    padicValInt.mul (prime_nonzero _ _) (by decide),prime_order,prime_val three Nat.prime_two]
  decide

include h

theorem lower_control :
    let S := graph D (⊤ : D.q.M.Sub Unit) 0
    let T := graph D (⊤ : D.q.M.Sub Unit) 9
    let P := D.sp three S
    let Q := D.sp three T
    directed D three 3 Q P = 1 ∧ directed D three 4 Q P = 2 ∧
    toll (D.T three).toMeasuredSubmoduleSystem P Q (floorAt D three _ 4) 54 = 2 ∧
    cost D three 4 (mixed (Unit ⊕ Unit) (54:ℤ)) (S.directSum T) = 2 := by
  intro S T P Q
  have a : padicValInt three.val 9 = 2 := prime_order three 2
  have g (n) := graph_depth h three (⊤ : D.q.M.Sub Unit) 9 (by decide) n
  unfold P Q S T
  rw [local_toll h three _ _ _ (by decide),mixed_at h,slot,ite_eq_right (by decide),
    order54,graph_dim,graph_profile h three _ _ (by decide)]
  simp only [g,a,top_mass h,Fintype.card_unit]
  norm_num

theorem repeated_four_layers :
    full D three (mixed Unit (81:ℤ)) ((⊤ : D.q.M.Sub Unit).directSum (⊤ : D.q.M.Sub Unit)) = 4 ∧
    full D three (mixed (Unit ⊕ Unit) (81:ℤ))
      ((graph D (⊤ : D.q.M.Sub Unit) 0).directSum (graph D (⊤ : D.q.M.Sub Unit) 27)) = 3 := by
  have a : padicValInt three.val 81 = 4 := prime_order three 4
  have b : padicValInt three.val 27 = 3 := prime_order three 3
  rw [block_full h three _ _ _ (by decide),block_full h three _ _ _ (by decide),
    same_input,graph_profile h three _ _ (by decide),a,b,top_mass h,Fintype.card_unit]
  norm_num

end SmithLayers.Measure
