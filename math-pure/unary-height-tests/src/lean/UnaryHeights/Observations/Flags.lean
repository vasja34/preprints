module

public import UnaryHeights.Observations.Line
public import UnaryHeights.Finite.Estimate

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

theorem rank_zero {T : ClosedSubmoduleSystem} (z : Fintype.card i = 0) (X : T.Sub i) :
    T.toLatticeSystem.logIndex X = 0 := by
  let _ := Fintype.card_eq_zero_iff.mp z
  have y : X = T.o.pow i := by
    apply Sub.ext
    intro f
    rw [Subsingleton.elim f 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [y]
  exact sub_self _

theorem flags (h : Line A B p) (n : ℕ) :
    ∀ {j : Type} [Fintype j], Fintype.card j = n →
    ∀ {X : (place A p).Sub j} {Y : (place B p).Sub j}, Both A B p X Y →
    (place A p).toLatticeSystem.logIndex X ≤ (place B p).toLatticeSystem.logIndex Y := by
  classical
  induction n with
  | zero =>
    intro j _ c X Y _
    rw [rank_zero c,rank_zero c]
  | succ n ih =>
    intro i _ c X Y a
    let e : i ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp [c])
    obtain ⟨j,f,r,s,u,v,w,b⟩ := split_off e
    rw [(place A p).integral_identity_eq_deg j f r s u v w b a.lat,(place B p).integral_identity_eq_deg j f r s u v w b a.flip.lat]
    have left := a.pair.split r j u
    have right := a.pair.map f
    have l := Both.lim left.tubes (shrink (((place A p).map_mem' r j u).2 X a.lat))
      (shrink (((place B p).map_mem' r j u).2 Y a.flip.lat))
    have t := Both.lim right.tubes (shrink (((place A p).map_mem' f s v).1 X a.lat))
      (shrink (((place B p).map_mem' f s v).1 Y a.flip.lat))
    exact add_le_add (ih (Fintype.card_fin n) l) (on_line h t)

theorem lines : Line A B p ↔ Equal A B p := by
  constructor
  · intro h
    exact from_positive h
  · exact fun e x => signs.mpr e x

def Apart (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) :=
  ∃ x : Word Unit, x.height B p < 0 ∧ 0 < x.height A p

theorem apart : Apart A B p ↔ ¬ Equal A B p := by
  constructor
  · rintro ⟨x,l,r⟩ e
    exact (not_lt_of_ge l.le) (lines.mpr e x r)
  · intro h
    have g : ¬ Line A B p := h ∘ lines.mp
    unfold Line at g
    push Not at g
    obtain ⟨x,t,u⟩ := g
    obtain ⟨q,l,r⟩ := exists_rat_btwn (u.trans_lt t)
    refine ⟨.move (q / Fintype.card Unit) x,?_⟩
    rw [Word.test,Word.test]
    exact ⟨sub_neg.mpr l,sub_pos.mpr r⟩

end HeightTest
