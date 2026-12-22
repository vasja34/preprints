module

public import UnaryHeights.Observations.Obstruction

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

def Clash (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∃ (i k : Type) (_ : Fintype i) (_ : Fintype k) (t : Matrix k i ℤ) (x : Word i) (y : Word k),
    x.height A p = x.height B p ∧ y.height A p = y.height B p ∧
    (Word.add t x y).height A p < (Word.add t x y).height B p ∧
    (Word.cut t x y).height B p < (Word.cut t x y).height A p

def LocalStep (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ {i k : Type} [Fintype i] [Fintype k] (t : Matrix k i ℤ) (x : Word i) (y : Word k),
    x.height A p = x.height B p → y.height A p = y.height B p →
    (Word.add t x y).height A p = (Word.add t x y).height B p

theorem step (f : Profiles A B) : LocalStep A B p ↔ Equal A B p := by
  constructor
  · intro h j _ e
    induction e with
    | base _ => rw [Word.ground,Word.ground]
    | seed n t => rw [Word.closed_form,Word.closed_form,f t]
    | move r _ g => rw [Word.offset,Word.offset,g]
    | add t x y s r => exact h t x y s r
    | cut t x y s r =>
      have g := Word.conservation A p t x y
      rw [s,r,h t x y s r,← Word.conservation B p t x y] at g
      exact add_left_cancel g
  · exact fun h _ _ _ _ _ _ _ _ _ => h _

theorem first (f : Profiles A B) : ¬ Equal A B p ↔ Clash A B p ∨ Clash B A p := by
  constructor
  · intro g
    have u : ¬ LocalStep A B p := fun e => g ((step f).mp e)
    unfold LocalStep at u
    push Not at u
    obtain ⟨i,k,h,j,t,x,y,l,r,n⟩ := u
    have z := Word.conservation A p t x y
    rw [l,r,← Word.conservation B p t x y] at z
    rcases lt_or_gt_of_ne n with a|a
    · exact Or.inl ⟨i,k,h,j,t,x,y,l,r,a,by linarith⟩
    · exact Or.inr ⟨i,k,h,j,t,x,y,l.symm,r.symm,a,by linarith⟩
  · rintro (⟨_,_,_,_,t,x,y,_,_,d,_⟩|⟨_,_,_,_,t,x,y,_,_,d,_⟩) e
    · exact d.ne (e (.add t x y))
    · exact d.ne (e (.add t x y)).symm

theorem equal_volume {X : (place A p).Sub i} {Y : (place B p).Sub i}
    (e : Equal A B p) (h : Both A B p X Y) :
    (place A p).toLatticeSystem.logIndex X = (place B p).toLatticeSystem.logIndex Y :=
  le_antisymm (flags (lines.mpr e) _ rfl h) (flags (lines.mpr (Equal.flip e)) _ rfl h.flip)

end HeightTest
