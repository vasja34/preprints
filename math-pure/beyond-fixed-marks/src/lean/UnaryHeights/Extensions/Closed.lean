module

public import UnaryHeights.Extensions.Prices

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Frame
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame T N)
  {i k : Type} [Fintype i] [Fintype k] {X Y : T.Sub i} {Z : T.Sub k}

def send (S : Sublattice (T.Sub i)) (sub : S ≤ T.C i) : Sublattice (N.Sub i) where
  carrier := f.j '' (S : Set _)
  supClosed' := by
    rintro _ ⟨A,m,rfl⟩ _ ⟨B,n,rfl⟩
    exact ⟨_, S.sup_mem m n,f.add (sub m) (sub n)⟩
  infClosed' := by
    rintro _ ⟨A,m,rfl⟩ _ ⟨B,n,rfl⟩
    exact ⟨_, S.inf_mem m n,f.meet (sub m) (sub n)⟩

abbrev L (i : Type) [Fintype i] := f.send (T.L i) (T.L_le_C i)
abbrev C (i : Type) [Fintype i] := f.send (T.C i) le_rfl

theorem mem_l (h : X ∈ T.L i) : f.j X ∈ f.L i := ⟨X,h,rfl⟩
theorem mem_c (h : X ∈ T.C i) : f.j X ∈ f.C i := ⟨X,h,rfl⟩

def iso (S : Sublattice (T.Sub i)) (sub : S ≤ T.C i) : S ≃o f.send S sub where
  toFun x := ⟨f.j x.1, x.1, x.2, rfl⟩
  invFun y := ⟨y.2.choose,y.2.choose_spec.1⟩
  left_inv x := Subtype.ext (f.inj (sub (Exists.choose_spec
    (show f.j x.1 ∈ f.j '' (S : Set _) from ⟨x.val,x.2,rfl⟩)).1) (sub x.2)
    (Exists.choose_spec (show f.j x.1 ∈ f.j '' (S : Set _) from ⟨x.val,x.2,rfl⟩)).2)
  right_inv y := Subtype.ext (y.2.choose_spec.2)
  map_rel_iff' := fun {x y} => f.ord (sub x.2) (sub y.2)

abbrev lat (i : Type) [Fintype i] : T.L i ≃o f.L i := f.iso (T.L i) (T.L_le_C i)
abbrev cl (i : Type) [Fintype i] : T.C i ≃o f.C i := f.iso (T.C i) le_rfl

open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
theorem closed (i : Type) [Fintype i] : IsClosed (↑(f.L i) : Set (N.Sub i)) := by
  have h : IsClosed (↑(T.L i) : Set (T.Sub i)) := by
    apply IsSeqClosed.isClosed
    intro A X h t
    exact T.closed A X h (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mp t)
  have : CompleteSpace ↥(T.L i) := @IsClosed.completeSpace_coe _ _ _ _ h
  have iso : Isometry (fun X : T.L i => f.j X.val) := by
    intro X Y
    have x := T.L_le_C i X.property
    have y := T.L_le_C i Y.property
    rw [Subtype.edist_eq,EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,f.rel x y,f.rel y x]
  change IsClosed (f.j '' (↑(T.L i) : Set (T.Sub i)))
  rw [Set.image_eq_range]
  exact iso.isClosedEmbedding.isClosed_range

def shift (s : ℝ) (i : Type) [Fintype i] : f.L i ≃o f.L i :=
  ((f.lat i).symm.trans (T.shift s i)).trans (f.lat i)

theorem shift_j (s : ℝ) (x : T.L i) :
    (f.shift s i (f.lat i x)).val = f.j (T.shift s i x).val := by
  change (f.lat i (T.shift s i ((f.lat i).symm (f.lat i x)))).val = _
  rw [OrderIso.symm_apply_apply]
  rfl

theorem origin (i : Type) [Fintype i] : f.j (T.o.pow i) = (f.j T.o).pow i :=
  f.power i ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem

end Frame
end LocalExtensions
