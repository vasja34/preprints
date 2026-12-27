module

public import SmithEntropy.Scalar

@[expose] public section
noncomputable section

/-! An enumeration orders only the columns already selected. The pivot decision itself never depends on this enumeration. -/

namespace SmithEntropy.Flag

open Module Submodule Function
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical

structure Order where
  list : R → Label R n
  inj : Injective list
  all : Set.range list = chosen u v n

def Order.block (o : Order u v) : Matrix R R ℤ := Matrix.of fun j i => vector v (o.list i) j

variable [Fintype R]

theorem ordered (h : complete u v) : Nonempty (Order u v) := by
  obtain ⟨f,hf,e⟩ := chosen_range u v h
  exact ⟨f,hf,e⟩

variable {u v} (o : Order u v)

theorem Order.li : LinearIndependent ℚ (col v ∘ o.list) := by
  have li := independent u v le_rfl
  let f : R → chosen u v n := fun j => ⟨o.list j, by rw [← o.all]; exact Set.mem_range_self _⟩
  exact LinearIndependent.comp li f (fun _ _ h => o.inj (congrArg Subtype.val h))

theorem Order.int_li : LinearIndependent ℤ (vector v ∘ o.list) := by
  apply LinearIndependent.of_comp (rat R)
  exact o.li.restrict_scalars' ℤ

theorem Order.nonsingular (h : complete u v) : (o.block u v).det ≠ 0 := by
  have sp : ⊤ ≤ span ℚ (Set.range (col v ∘ o.list)) := by
    rw [Set.range_comp,o.all,same_span u v le_rfl,h]
  let b := Basis.mk o.li sp
  have unit := (Pi.basisFun ℚ R).isUnit_det b
  have m : (Pi.basisFun ℚ R).toMatrix b = (o.block u v).map (fun x => (x:ℚ)) := by
    ext j i
    rw [Basis.toMatrix_apply, Pi.basisFun_repr]
    simp only [b,Basis.mk_apply];rfl
  rw [Basis.det_apply, m,←Int.cast_det] at unit
  exact fun e => unit.ne_zero (by rw [e];simp)

theorem Order.det_product (h : complete u v) :
    ∏ i, step u v i = (o.block u v).det.natAbs := by
  rw [step_product u v h,raw,←o.all, ←Set.range_comp]
  let b := Basis.span o.int_li
  rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ R) _ b, Basis.det_apply]
  congr 2
  ext j i
  rw [Basis.toMatrix_apply,Pi.basisFun_repr]
  exact congrArg (fun x => (x.val : R → ℤ) j) (Basis.span_apply o.int_li i)

theorem steps_pos (h : complete u v) : 0 < ∏ i, step u v i := by
  obtain ⟨o⟩ := ordered u v h
  rw [o.det_product h]
  exact Int.natAbs_pos.mpr (o.nonsingular h)

end SmithEntropy.Flag
