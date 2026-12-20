module

public import AbsoluteShtuka.Realization.LocalSpace

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization.Domain
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Filter Topology
set_option maxHeartbeats 1200000
variable (T : ClosedSubmoduleSystem) {i : Type} [Fintype i]

def sub (U : Sublattice (T.Sub i)) : Sublattice ((core T).Sub i) where
  carrier := {X | up T X ∈ U}
  supClosed' := fun X h Y k => U.sup_mem (show up T X ∈ U from h) (show up T Y ∈ U from k)
  infClosed' := fun X h Y k => U.inf_mem (show up T X ∈ U from h) (show up T Y ∈ U from k)

def base : (core T).Sub Unit :=
  pack T T.o ((least T).contains Unit (T.L_le_C Unit (by
    simpa only [Sub.n_identity] using T.pow_mem Unit)))

abbrev latt (i : Type) [Fintype i] := sub T (T.L i)
abbrev cls (i : Type) [Fintype i] := sub T (T.C i)
abbrev liftL (X : latt T i) : T.L i := ⟨up T X.1,X.2⟩
def lowerL (X : T.L i) : latt T i :=
  ⟨pack T X.1 ((least T).contains i (T.L_le_C i X.2)),X.2⟩

def shift (s : ℝ) (i : Type) [Fintype i] : latt T i ≃o latt T i :=
  let e : latt T i ≃o T.L i :=
    { toFun := liftL T
      invFun := lowerL T
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  (e.trans (T.shift s i)).trans e.symm

open Classical in
def back (Y : T.Sub i) : (core T).Sub i :=
  if h : Y ∈ parts T i then pack T Y h else ⊥

theorem up_back {Y : T.Sub i} (h : Y ∈ T.C i) : up T (back T Y) = Y := by
  unfold back
  split
  · rfl
  · rename_i e
    exact (e ((least T).contains i h)).elim

def scale (s : ℝ) (X : (core T).Sub i) := back T (T.scale s (up T X))

theorem scale_up (s : ℝ) (X : (core T).Sub i) (h : X ∈ cls T i) :
    up T (scale T s X) = T.scale s (up T X) := up_back T (T.scale_mem_C s _ h)

theorem basis (s : ℝ) (i : Type) [Fintype i] :
    up T (scale T s ((base T).pow i)) = T.scale s (T.o.pow i) :=
  scale_up T s _ (T.L_le_C i (T.pow_mem i))

def scaled : LatticeSystem.{0} ℤ where
  toCompleteMeasuredSubmoduleSystem := space T
  o := base T
  L := latt T
  pow_mem := T.pow_mem
  fin X h := T.fin (up T X) h
  inf_comap_mem t X h Y k := T.inf_comap_mem t (up T X) h (up T Y) k
  map_sup_mem t X h Y k := T.map_sup_mem t (up T X) h (up T Y) k
  map_mem' t s e := ⟨fun X h => (T.map_mem' t s e).1 (up T X) h,
    fun X h => (T.map_mem' t s e).2 (up T X) h⟩
  directSum_mem X h Y k := T.directSum_mem (up T X) h (up T Y) k
  closed A B h e := T.closed (fun n => up T (A n)) (up T B) h e
  shift := shift T
  shift_add s t i _ X := Subtype.ext (inject T (congrArg
    (fun Y : T.L i => Y.val) (T.shift_add s t i (liftL T X))))
  rel_shift_shift s i _ X Y := T.rel_shift_shift s i (liftL T X) (liftL T Y)
  pow_le_shift_and_rel_eq := T.pow_le_shift_and_rel_eq
  shift_map_sup s _ _ _ _ t X Y := inject T (T.shift_map_sup s t (liftL T X) (liftL T Y))
  shift_inf_comap s _ _ _ _ t X Y := inject T (T.shift_inf_comap s t (liftL T X) (liftL T Y))
  shift_map_and_comap r _ _ _ _ _ t s h X := ⟨inject T (T.shift_map_and_comap r t s h (liftL T X)).1,
    inject T (T.shift_map_and_comap r t s h (liftL T X)).2⟩
  shift_directSum r _ _ _ _ X Y := inject T (T.shift_directSum r (liftL T X) (liftL T Y))

#print axioms scale_up
#print axioms scaled
end AbsoluteShtuka.Realization.Domain
