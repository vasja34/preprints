module

public import AbsoluteShtuka.Realization.LocalCore

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization.LocalCore
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} (R : Pair T) {i : Type} [Fintype i]

def parent (X : R.lat i) : T.L i := ⟨X.1,R.small i X.2⟩

theorem stay (s : ℝ) (X : R.lat i) : (T.shift s i (parent R X)).1 ∈ R.lat i := by
  have h := R.shift (-s) X.1 X.2
  change T.scale (-s) (parent R X).val ∈ R.lat i at h
  rw [T.scale_eq_shift_neg,neg_neg] at h
  exact h

theorem zero_shift (X : T.L i) : T.shift 0 i X = X :=
  (T.shift 0 i).injective (by rw [← T.shift_add, add_zero])

def restrict (s : ℝ) (i : Type) [Fintype i] : R.lat i ≃o R.lat i where
  toFun X := ⟨_,stay R s X⟩
  invFun X := ⟨_,stay R (-s) X⟩
  left_inv X := by
    apply Subtype.ext
    change (T.shift (-s) i (T.shift s i (parent R X))).1 = (parent R X).1
    rw [← T.shift_add,neg_add_cancel,zero_shift]
  right_inv X := by
    apply Subtype.ext
    change (T.shift s i (T.shift (-s) i (parent R X))).1 = (parent R X).1
    rw [← T.shift_add,add_neg_cancel,zero_shift]
  map_rel_iff' := by
    intro X Y
    exact (T.shift s i).le_iff_le (x := parent R X) (y := parent R Y)

def narrow : ClosedSubmoduleSystem where
  toCompleteMeasuredSubmoduleSystem := T.toCompleteMeasuredSubmoduleSystem
  o := T.o
  L := R.lat
  C := R.cl
  pow_mem := R.basic
  fin X h := T.fin X (R.small _ h)
  inf_comap_mem := R.inv
  map_sup_mem := R.add
  map_mem' := R.split
  directSum_mem := R.sum
  closed := R.closed
  shift := restrict R
  shift_add s t i _ X := Subtype.ext (congrArg (fun a : T.L i => a.val) (T.shift_add s t i (parent R X)))
  rel_shift_shift s i _ X Y := T.rel_shift_shift s i (parent R X) (parent R Y)
  pow_le_shift_and_rel_eq := T.pow_le_shift_and_rel_eq
  shift_map_sup s _ _ _ _ t X Y := T.shift_map_sup s t (parent R X) (parent R Y)
  shift_inf_comap s _ _ _ _ t X Y := T.shift_inf_comap s t (parent R X) (parent R Y)
  shift_map_and_comap r _ _ _ _ _ t s h X := T.shift_map_and_comap r t s h (parent R X)
  shift_directSum r _ _ _ _ X Y := T.shift_directSum r (parent R X) (parent R Y)
  L_le_C := R.sub
  bot_mem' := R.zero
  map_mem_C := R.map
  inf_comap_mem_C := R.pull
  directSum_mem_C := R.diag
  scale := T.scale
  scale_mem_C := R.scale
  scale_eq_shift_neg t _ _ X := T.scale_eq_shift_neg t (parent R X)
  scale_le t ht _ _ X h := T.scale_le t ht X (R.inside _ h)
  scale_sup_scale t u _ _ X h := T.scale_sup_scale t u X (R.inside _ h)
  sup_scale_mem_L := R.thicken
  rel_eq_iSup_rel_sup_scale X h Y k := T.rel_eq_iSup_rel_sup_scale X (R.inside _ h) Y (R.inside _ k)
  limit := R.limit
  tails X h := T.tails X (R.small _ h)

#print axioms restrict
#print axioms narrow
end AbsoluteShtuka.Realization.LocalCore
