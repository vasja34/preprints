module

public import SmithEntropy.Arithmetic

@[expose] public section
noncomputable section

/-! An endpoint check in the submodule system itself. The difference of the two entries splits over the two named cuts. -/

namespace SmithEntropy.ArithmeticTest

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Laws
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem endpoint (D : Data) (U : Bool → D.q.M.Sub Unit)
    (spans : U false ⊔ U true = ⊤) : stages D U 1 = ⊤ := by
  apply top_unique
  rw [Sub.iff_iff_const]
  intro x _
  have hd : (fun _ : Unit => x false - x true) ∈ (U false ⊔ U true).1 := by
    rw [spans, Sub.sub_eq_top_order_on_submodules_measured_systems]
    exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp hd
  have e : a () + b () = x false - x true := congrFun eq ()
  let y : Bool → D.q.M.W := fun j => if j then -b () else a ()
  let z := x true + b ()
  apply Submodule.mem_sup.mpr
  refine ⟨y,(BinaryForms.iff_equiv_identity U y).mpr ?_,(fun _ => z),
    Sub.scalar_column_image_iff.mpr ⟨z,Submodule.mem_top,by simp⟩,?_⟩
  · intro j
    cases j
    · exact ha
    · exact Submodule.neg_mem _ hb
  · ext j
    simp only [Pi.add_apply]
    cases j
    · change a () + (x true + b ()) = x false
      rw [← add_assoc, add_right_comm, e, sub_add_cancel]
    · change -b () + (x true + b ()) = x true
      rw [add_left_comm, neg_add_cancel, add_zero]

end SmithEntropy.ArithmeticTest
