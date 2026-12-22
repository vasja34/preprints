module

public import UnaryHeights.Extensions.Absolute
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SubEqTop
public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.KerCongr

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

structure Base where
  T : ArithmeticProofFramework.ClosedSubmoduleSystem
  p : Nat.Primes
  typical : T.SubmoduleSystemSubCondition p.val

namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

abbrev V := Inside.U b.T
abbrev SubU (i : Type) := Submodule ℤ (i → b.V)
abbrev op (t : Matrix k i ℤ) := arithmeticAction b.V t

def forget (i : Type) : (i → b.V) →ₗ[ℤ] (i → b.T.W) where
  toFun x a := (x a).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sect (X : b.T.Sub i) : b.SubU i where
  carrier := {v | b.forget i v ∈ X.val}
  zero_mem' := X.val.zero_mem
  add_mem' := fun h k => X.val.add_mem h k
  smul_mem' := fun n _ h => X.val.toAddSubgroup.zsmul_mem h n

omit [Fintype i] in
theorem scalar (n : ℤ) (h : n ≠ 0) :
    Function.Bijective (fun x : i → b.V => n • x) := by
  have f := Inside.units b.typical n h
  exact ⟨fun _ _ e => funext fun j => f.1 (congrFun e j),
    fun x => by
      choose y hy using fun j => f.2 (x j)
      exact ⟨y,funext hy⟩⟩

theorem lift {X : b.T.Sub i} (x : X ∈ b.T.C i) {v} (e : v ∈ X.val) :
    ∃ y ∈ b.sect X, b.forget i y = v :=
  ⟨fun j => ⟨v j,Inside.supported b.T x e j⟩,e,rfl⟩

omit [Fintype i] in
theorem forget_inj : Function.Injective (b.forget i) :=
  fun _ _ h => funext fun j => Subtype.ext (congrFun h j)

abbrev old (t : Matrix k i ℤ) := @arithmeticAction ℤ _ b.T.W _ b.T.mod i k _ t

omit [Fintype k] in
theorem commute (t : Matrix k i ℤ) (v : i → b.V) :
    b.forget k (b.op t v) = b.old t (b.forget i v) := by
  funext j
  have e : b.T.mod = AddCommGroup.toIntModule b.T.W := Subsingleton.elim _ _
  rw [old,e]
  change ((∑ a, t j a • v a : b.V) : b.T.W) = ∑ a, t j a • (v a).val
  exact (map_sum (Inside.U b.T).subtype (fun a => t j a • v a) _).trans
    (Finset.sum_congr rfl fun a _ => map_zsmul (Inside.U b.T).subtype _ _)

theorem zero (i : Type) [Fintype i] : b.sect (⊥ : b.T.Sub i) = ⊥ := by
  apply bot_unique
  intro v h
  exact b.forget_inj (show b.forget i v = b.forget i 0 from h)

variable {X Y : b.T.Sub i} {Z : b.T.Sub k}
theorem le (x : X ∈ b.T.C i) : b.sect X ≤ b.sect Y ↔ X ≤ Y :=
  Inside.faithful b.T (Y := Y) x

theorem inj (x : X ∈ b.T.C i) (y : Y ∈ b.T.C i) (h : b.sect X = b.sect Y) :
    X = Y := le_antisymm ((b.le x).mp h.le) ((b.le y).mp h.ge)

theorem meet (X Y : b.T.Sub i) : b.sect (X ⊓ Y) = b.sect X ⊓ b.sect Y := rfl

theorem plus (x : X ∈ b.T.C i) (y : Y ∈ b.T.C i) :
    b.sect (X ⊔ Y) = b.sect X ⊔ b.sect Y := by
  refine le_antisymm ?_ (sup_le ((b.le x).mpr le_sup_left) ((b.le y).mpr le_sup_right))
  intro v h
  obtain ⟨a,ha,c,hc,e⟩ := add_iff_s_identity.mp (show b.forget i v ∈ (X ⊔ Y).val from h)
  obtain ⟨a',m,rfl⟩ := b.lift x ha
  obtain ⟨c',l,rfl⟩ := b.lift y hc
  exact Submodule.mem_sup.mpr ⟨_,m,_,l,b.forget_inj ((map_add _ _ _).trans e)⟩

theorem image (t : Matrix k i ℤ) (x : X ∈ b.T.C i) :
    b.sect (X.map t) = (b.sect X).map (b.op t) := by
  ext v
  change (∃ a ∈ X.val, b.old t a = b.forget k v) ↔ ∃ a ∈ b.sect X, b.op t a = v
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨y,m,rfl⟩ := b.lift x h
    exact ⟨_,m,b.forget_inj ((b.commute t y).trans e)⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨b.forget i a,h,(b.commute t a).symm⟩

theorem inverse (t : Matrix k i ℤ) (Z : b.T.Sub k) :
    b.sect (Z.comap t) = (b.sect Z).comap (b.op t) := by
  ext v
  change b.old t (b.forget i v) ∈ Z.val ↔ b.forget k (b.op t v) ∈ Z.val
  rw [b.commute]
end Base

end CoveredGeometry
