module

public import AbsoluteShtuka.Profiles.Bounds

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.MapRelIffMapInfTheory
open scoped ENNReal
variable {M : SubmoduleSystem.{0} ℤ} {i j : Type} [Fintype i] [Fintype j]

def cols (X Y : M.Sub i) : M.Sub (i × Bool) :=
  Sub.pi fun b : Bool => if b then Y else X

def row (U V : M.Sub Unit) : M.Sub Bool := supportEqAlgebraMap (Equiv.punitProd Bool) (cols U V)

theorem columns {X Y : M.Sub i} {x : i × Bool → M.W} : x ∈ (cols X Y).val ↔
    (fun a => x (a,false)) ∈ X.val ∧ (fun a => x (a,true)) ∈ Y.val := by
  simp only [cols,Sub.submodule_system_iff,Bool.forall_bool, Bool.false_eq_true,↓reduceIte]

theorem rows (U V : M.Sub Unit) (i : Type) [Fintype i] :
    (row U V).mvPolynomialIffEval i = cols (U.pow i) (V.pow i) := by
  apply Sub.ext
  intro x
  simp only [row,Sub.sub_iff_comap_submodule_eq_direct_sum,iff_sub_finite_mass_systems,columns,Equiv.punitProd_apply,Sub.aeval_mem_submodule_fix_sub,forall_and]

theorem row_le {U V W Z : M.Sub Unit} (a : U ≤ V) (b : W ≤ Z) : row U W ≤ row V Z :=
  (supportEqAlgebraMap _).monotone fun _ h => columns.mpr ⟨a (columns.mp h).1,b (columns.mp h).2⟩

theorem cols_le {U V W Z : M.Sub i} (a : U ≤ V) (b : W ≤ Z) : cols U W ≤ cols V Z :=
  fun _ h => columns.mpr ⟨a (columns.mp h).1,b (columns.mp h).2⟩

theorem cols_inf (X Y U V : M.Sub i) :
    cols X Y ⊓ cols U V = cols (X ⊓ U) (Y ⊓ V) := by
  unfold cols
  rw [← Sub.sub_identity_det_eq_from_cols]
  congr 1
  funext b; cases b <;> rfl

theorem cols_sup (X Y U V : M.Sub i) :
    cols X Y ⊔ cols U V = cols (X ⊔ U) (Y ⊔ V) := by
  unfold cols
  rw [← Sub.sub_identity_order_on_submodules]
  congr 1
  funext b; cases b <;> rfl

theorem cols_map (t : Matrix j i ℤ) (X Y : M.Sub i) :
    (cols X Y).map (supportLeCard Bool t) = cols (X.map t) (Y.map t) := by
  unfold cols
  rw [map_pi_submodules]
  congr 1
  funext b; cases b <;> rfl

theorem cols_pre (t : Matrix j i ℤ) (X Y : M.Sub j) :
    (cols X Y).comap (supportLeCard Bool t) = cols (X.comap t) (Y.comap t) := by
  unfold cols
  rw [sub_identity_sub_order_iso]
  congr 1
  funext b; cases b <;> rfl

theorem cols_index (N : Space) (X Y U V : N.toSubmoduleSystem.Sub i) :
    N.rel (cols X Y) (cols U V) = N.rel X U + N.rel Y V := by
  rw [cols,cols,N.rel_identity_measured_systems,Fintype.sum_bool,add_comm]
  rfl

#print axioms rows
#print axioms cols_index
#print axioms cols_map
#print axioms cols_pre
end AbsoluteShtuka.Profiles
