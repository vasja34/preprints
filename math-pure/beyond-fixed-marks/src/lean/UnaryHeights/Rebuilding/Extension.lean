module

public import UnaryHeights.Rebuilding.Transfer

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]
variable {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame b.T N) (h : Divided N.toSubmoduleSystem)

def Related (X : b.space.Sub i) (Y : N.Sub i) : Prop :=
  ∃ (k : Type) (_ : Fintype k) (t : Matrix k i ℤ) (P : b.T.Sub k),
    P ∈ b.T.C k ∧ (b.frame.j P).comap t = X ∧ (f.j P).comap t = Y

theorem exists_image (X : b.space.Sub i) : ∃ Y, b.Related f X Y := by
  obtain ⟨k,l,t,P,p,rfl⟩ := b.one_step X
  exact ⟨_,k,l,t,P,p,rfl,rfl⟩

def send (X : b.space.Sub i) := (b.exists_image f X).choose

theorem related (X : b.space.Sub i) : b.Related f X (b.send f X) :=
  (b.exists_image f X).choose_spec

include h
theorem coherent {X Y : b.space.Sub i} {P Q : N.Sub i}
    (x : b.Related f X P) (y : b.Related f Y Q) :
    N.rel P Q = b.space.rel X Y := by
  obtain ⟨_,_,a,_,p,rfl,rfl⟩ := x
  obtain ⟨_,_,t,_,s,rfl,rfl⟩ := y
  exact b.price f h a t p s

theorem isometry (X Y : b.space.Sub i) :
    N.rel (b.send f X) (b.send f Y) = b.space.rel X Y :=
  b.coherent f h (b.related f X) (b.related f Y)

theorem sends {X : b.space.Sub i} {Y : N.Sub i} (e : b.Related f X Y) : b.send f X = Y :=
  le_antisymm (N.strict ((b.coherent f h (b.related f X) e).trans (b.space.rel_eq_zero_of_le le_rfl)))
    (N.strict ((b.coherent f h e (b.related f X)).trans (b.space.rel_eq_zero_of_le le_rfl)))

theorem on_pull (a : Matrix k i ℤ) {S : b.T.Sub k} (s : S ∈ b.T.C k) :
    b.send f ((b.frame.j S).comap a) = (f.j S).comap a :=
  b.sends f h ⟨k,inferInstance,a,S,s,rfl,rfl⟩

theorem on_mark {S : b.T.Sub i} (s : S ∈ b.T.C i) : b.send f (b.frame.j S) = f.j S := by
  classical
  simpa only [comap_one] using b.on_pull f h (1 : Matrix i i ℤ) s

theorem on_push (a : Matrix i k ℤ) {S : b.T.Sub i} (s : S ∈ b.T.C i) :
    b.send f (b.frame.j S ⊔ (⊤ : b.space.Sub k).map a) = f.j S ⊔ (⊤ : N.Sub k).map a := by
  obtain ⟨_,t,u⟩ := Divided.split a
  have e := b.on_pull f h t (b.T.map_mem_C t _ s)
  rw [b.frame.image t s,f.image t s,algebra_map_eq_i,algebra_map_eq_i,← (u (L:=b.space.toSubmoduleSystem) (own b)).2,← (u h).2] at e
  exact e

theorem presentation (X : b.space.Sub i) :
    ∃ (P : b.T.Sub i) (a : Matrix i i ℤ), P ∈ b.T.C i ∧
      b.frame.j P ⊔ (⊤ : b.space.Sub i).map a = X ∧
      f.j P ⊔ (⊤ : N.Sub i).map a = b.send f X := by
  obtain ⟨_,_,t,S,s,rfl⟩ := b.one_step X
  obtain ⟨P,a,p,u⟩ := b.uniform t s
  exact ⟨P,a,p,(u b.frame (own b)).symm,((b.on_pull f h t s).trans (u f h)).symm⟩
end Base

end CoveredGeometry
