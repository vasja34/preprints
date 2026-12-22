module

public import UnaryHeights.Rebuilding.Stability

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Copies
variable {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{0} R) (I : Type) {i k : Type}

abbrev V := I →₀ M.W
def col (x : i → V M I) (u : I) (a : i) := x a u
def expand (X : M.Sub i) : Submodule R (i → V M I) where
  carrier := {x | ∀ u, col M I x u ∈ X.val}
  zero_mem' _ := X.val.zero_mem
  add_mem' h g u := X.val.add_mem (h u) (g u)
  smul_mem' a _ h u := X.val.smul_mem a (h u)

theorem reflect [Fintype i] [Nonempty I] {X Y : M.Sub i} :
    expand M I X ≤ expand M I Y ↔ X ≤ Y := by
  classical
  refine ⟨fun h x m => ?_,fun h _ m u => h (m u)⟩
  let u := Classical.arbitrary I
  let y (a : i) := Finsupp.single u (x a)
  have z : y ∈ expand M I X := by
    intro v
    by_cases e : u = v
    · subst v
      rw [show col M I y u = x from funext fun _ => Finsupp.single_eq_same];exact m
    · have t : col M I y v = 0 := funext fun a => by simp [col,y,e]
      rw [t]
      exact X.val.zero_mem
  have eq : col M I y u = x := funext fun _ => Finsupp.single_eq_same
  exact eq ▸ h z u

theorem stitch [Fintype i] (x : i → V M I) (P : (i → M.W) → (k → M.W) → Prop)
    (zero : P 0 0) (h : ∀ u, ∃ y, P (col M I x u) y) :
    ∃ y : k → V M I, ∀ u, P (col M I x u) (col M I y u) := by
  classical
  choose y hy using h
  let U : Set I := ⋃ a, (↑(x a).support : Set I)
  have hu : U.Finite := Set.finite_iUnion fun a => (x a).support.finite_toSet
  let f (b : k) (u : I) := if u ∈ U then y u b else 0
  have fin (b : k) : (Function.support (f b)).Finite := by
    apply hu.subset
    intro u e
    by_contra n
    exact e (ite_eq_right n)
  let z (b : k) := Finsupp.ofSupportFinite (f b) (fin b)
  refine ⟨z,fun u => ?_⟩
  by_cases e : u ∈ U
  · have d : col M I z u = y u := funext fun b => ite_eq_left e
    rw [d];exact hy u
  · have d : col M I z u = 0 := funext fun b => ite_eq_right e
    have c : col M I x u = 0 := by
      funext a
      by_contra n
      exact e (Set.mem_iUnion.mpr ⟨a,Finsupp.mem_support_iff.mpr n⟩)
    rw [c,d]
    exact zero

theorem bottom [Fintype i] : expand M I (⊥ : M.Sub i) = ⊥ := by
  apply bot_unique
  intro x h
  change x = 0
  funext a
  exact Finsupp.ext fun u => congrFun (show col M I x u = 0 from h u) a

theorem plus [Fintype i] (X Y : M.Sub i) :
    expand M I (X ⊔ Y) = expand M I X ⊔ expand M I Y := by
  refine le_antisymm ?_ (sup_le (fun _ h u => (show X ≤ X ⊔ Y from le_sup_left) (h u))
    (fun _ h u => (show Y ≤ X ⊔ Y from le_sup_right) (h u)))
  intro x h
  obtain ⟨z,hz⟩ := stitch M I x (fun v y => y ∈ X.val ∧ v - y ∈ Y.val)
    ⟨X.val.zero_mem,by rw [sub_zero];exact Y.val.zero_mem⟩ (fun u => by
      obtain ⟨y,m,w,n,e⟩ := add_iff_s_identity.mp (h u)
      exact ⟨y,m,by rw [← e,add_sub_cancel_left];exact n⟩)
  exact Submodule.mem_sup.mpr ⟨z,fun u => (hz u).1,x-z,fun u => (hz u).2,add_sub_cancel _ _⟩

theorem inter [Fintype i] (X Y : M.Sub i) :
    expand M I (X ⊓ Y) = expand M I X ⊓ expand M I Y := by
  ext x
  exact ⟨fun h => ⟨fun u => (h u).1,fun u => (h u).2⟩,fun h u => ⟨h.1 u,h.2 u⟩⟩
end Copies

end CoveredGeometry
