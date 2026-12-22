module

public import UnaryHeights.Extensions.Global

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
open MinimalSystems RankComparison
abbrev family (w : Weights) := Modify.reduced Ω (foreignPart Ω w)
def κ (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := ker (place A p).toMeasuredSubmoduleSystem (other p)
def δ (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := defect (place A p).toMeasuredSubmoduleSystem (other p)

theorem value (w : Weights) (p) : κ (family w) p = w p ∧ δ (family w) p = w p :=
  let g := Modify.reads Ω (foreignPart Ω w) p (other p)
  ⟨g.1.trans (realize Ω p (w p)).k,g.2.trans (realize Ω p (w p)).d⟩

theorem minimal (w : Weights) : Minimal (family w) := Modify.minimal Ω (foreignPart Ω w) realized.1
theorem arithmetic (w : Weights) : Result (family w) := MinimalSystems.complete (minimal w)

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {w v : Weights}

theorem invariant (f : MapAt A B p)
    (r : ∀ i [Fintype i] X Y, (place B p).rel (f.app i X) (f.app i Y) = (place A p).rel X Y) :
    κ B p = κ A p ∧ δ B p = δ A p :=
  prices f (place A p).rel (place B p).rel r (other p)

theorem necessary {u} (h : Embeds A B u) : κ A = κ B ∧ δ A = δ B :=
  ⟨funext fun l => (invariant (u.2 l) (h.2 l).2.1).1.symm,
   funext fun l => (invariant (u.2 l) (h.2 l).2.1).2.symm⟩

theorem separates (a : κ (family w) = κ (family v)) : w = v := by
  funext l
  exact ENNReal.coe_injective (((value w l).1.symm.trans (congrFun a l)).trans (value v l).1)

theorem injective : Function.Injective family :=
  fun _ _ h => separates (congrArg κ h)

theorem no_map (h : w ≠ v) (u : Triple (family w) (family v)) : ¬ Embeds (family w) (family v) u :=
  fun e => h (separates (necessary e).1)

theorem classified : (∃! u, Embeds (family w) (family v) u) ↔ w = v := by
  constructor
  · rintro ⟨u,h,_⟩
    exact separates (necessary h).1
  · rintro rfl
    apply (local_to_global (minimal w) (minimal w).1.2.1).mp
    exact fun l => ⟨_,identity _ l,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem bare (f : MapAt A B p) (h : κ A p = 0) : κ B p = 0 := by
  have e : (⊥ : (place A p).Sub Unit).comap (scalar (other p)) = ⊥ :=
    bot_unique ((place A p).strict h)
  have g := congrArg (f.app Unit) e
  rw [Hom.app_comap,map_bot] at g
  exact (place B p).rel_eq_zero_of_le g.le

theorem obstruction (p : Nat.Primes) : IsEmpty (MapAt (family 0) (family 1) p) := by
  constructor
  intro f
  have a : κ (family 0) p = 0 := (value 0 p).1.trans ENNReal.coe_zero
  have b : κ (family 1) p = 1 := (value 1 p).1.trans ENNReal.coe_one
  exact zero_ne_one ((bare f a).symm.trans b)

theorem collapse (p : Nat.Primes) (f : MapAt (family 1) (family 0) p) :
    ¬ Function.Injective (f.app Unit) := by
  intro inj
  have a : κ (family 0) p = 0 := (value 0 p).1.trans ENNReal.coe_zero
  have b : κ (family 1) p = 1 := (value 1 p).1.trans ENNReal.coe_one
  have e : (⊥ : (place (family 0) p).Sub Unit).comap (scalar (other p)) = ⊥ :=
    bot_unique ((place (family 0) p).strict a)
  have t : (⊥ : (place (family 1) p).Sub Unit).comap (scalar (other p)) = ⊥ := by
    apply inj
    rw [Hom.app_comap,map_bot,e]
  exact zero_ne_one (((place (family 1) p).rel_eq_zero_of_le t.le).symm.trans b)

end LocalExtensions
