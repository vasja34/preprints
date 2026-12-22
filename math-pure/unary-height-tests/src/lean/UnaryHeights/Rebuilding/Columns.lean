module

public import UnaryHeights.Rebuilding.Copies

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Copies
variable {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{0} R) (I : Type) {i k : Type}

variable [Fintype i] [Fintype k]
omit [Fintype k] in
theorem matrix (t : Matrix k i R) (x : i → V M I) (u : I) :
    col M I (arithmeticAction (V M I) t x) u = arithmeticAction M.W t (col M I x u) := by
  funext a
  change (FunLike.evalLinearMap R (V M I) u : V M I →ₗ[R] M.W) (arithmeticAction (V M I) t x a) = _
  rw [arithmetic_action_eq_sum,map_sum,arithmetic_action_eq_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

theorem forward (t : Matrix k i R) (X : M.Sub i) :
    expand M I (X.map t) = (expand M I X).map (arithmeticAction (V M I) t) := by
  apply le_antisymm
  · intro x h
    obtain ⟨z,hz⟩ := stitch M I x (fun v y => y ∈ X.val ∧ arithmeticAction M.W t y = v)
      ⟨X.val.zero_mem,map_zero _⟩ (fun u => spec_iff_top.mp (h u))
    refine ⟨z,fun u => (hz u).1,?_⟩
    funext j
    exact Finsupp.ext fun u => congrFun ((matrix M I t z u).trans (hz u).2) j
  · rintro _ ⟨x,m,rfl⟩ u
    exact spec_iff_top.mpr ⟨_,m u,(matrix M I t x u).symm⟩

theorem backward (t : Matrix k i R) (Y : M.Sub k) :
    expand M I (Y.comap t) = (expand M I Y).comap (arithmeticAction (V M I) t) := by
  ext x
  change (∀ u, arithmeticAction M.W t (col M I x u) ∈ Y.val) ↔
    ∀ u, col M I (arithmeticAction (V M I) t x) u ∈ Y.val
  simp only [matrix]

def linear : SubmoduleSystem.{0} R where
  W := V M I
  D _ := Set.range (expand M I)
  bot_mem i _ := ⟨_,bottom M I⟩
  inf_mem := by rintro i _ _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩;exact ⟨_,inter M I X Y⟩
  sup_mem := by rintro i _ _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩;exact ⟨_,plus M I X Y⟩
  map_mem := by rintro i k _ _ t _ ⟨X,rfl⟩;exact ⟨_,forward M I t X⟩
  comap_mem := by rintro i k _ _ t _ ⟨Y,rfl⟩;exact ⟨_,backward M I t Y⟩

variable [Nonempty I]
def equiv (i : Type) [Fintype i] : M.Sub i ≃o (linear M I).Sub i :=
  { toEquiv := Equiv.ofBijective (fun X => ⟨expand M I X,X,rfl⟩)
          ⟨fun _ _ e => le_antisymm ((reflect M I).mp (congrArg Subtype.val e).le)
            ((reflect M I).mp (congrArg Subtype.val e).ge),
           fun ⟨_,X,e⟩ => ⟨X,Subtype.ext e⟩⟩
    map_rel_iff' := reflect M I }

def hom : Hom M.toSubmoduleSystem (linear M I) where
  app i _ := { toFun := equiv M I i, map_inf' := (equiv M I i).map_inf,
               map_sup' := (equiv M I i).map_sup, map_bot' := (equiv M I i).map_bot,
               map_top' := (equiv M I i).map_top }
  app_map t X := Subtype.ext (forward M I t X)
  app_comap t Y := Subtype.ext (backward M I t Y)

end Copies

end CoveredGeometry
