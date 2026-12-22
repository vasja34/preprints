module

public import UnaryHeights.Extensions.Visible

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
open MinimalSystems
def Seen (T : ArithmeticProofFramework.ClosedSubmoduleSystem) : Prop :=
  ∀ X Y : T.Sub Unit, (∀ D ∈ T.C Unit, X ⊓ D ≤ Y) → X ≤ Y

def Covered (T : ArithmeticProofFramework.ClosedSubmoduleSystem) : Prop :=
  ∀ x : Unit → T.W, ∃ D ∈ T.C Unit, x ∈ D.val

theorem from_cover {T : ArithmeticProofFramework.ClosedSubmoduleSystem} (h : Covered T) : Seen T := by
  intro X Y g x m
  obtain ⟨D,d,t⟩ := h x
  exact g D d ⟨m,t⟩

theorem saturation {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {p : Nat.Primes} (ht : T.SubmoduleSystemSubCondition p.val)
    (q : Nat.Primes) {X : T.Sub Unit} (x : X ∈ T.C Unit) :
    X ≤ (⊤ : T.Sub Unit).map (scalar q) := by
  let s : ℝ := padicValInt p.val q.val
  have e : (T.scale (-s) X).map (scalar q) = X := by
    rw [scalar,ht _ (T.scale_mem_C _ _ x) _ (Int.natCast_ne_zero.mpr q.2.ne_zero)]
    change T.scale s (T.scale (-s) X) = X
    rw [← single_eq_mul _ _ x,add_neg_cancel,s_identity x]
  exact e.ge.trans (mono_identity _ le_top)

theorem detected {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {p : Nat.Primes} (ht : T.SubmoduleSystemSubCondition p.val)
    (h : Seen T) (q : Nat.Primes) : ker T.toMeasuredSubmoduleSystem q = 0 ∧ defect T.toMeasuredSubmoduleSystem q = 0 := by
  constructor
  · apply T.rel_eq_zero_of_le
    refine h _ _ fun D d => ?_
    exact (inf_comm _ _).le.trans (Bound.no_kernel ht d q).le
  · apply T.rel_eq_zero_of_le
    exact h _ _ fun _ d => inf_le_right.trans (saturation ht q d)

theorem excludes (w : Weights) (p : Nat.Primes) : ¬ Seen (place (Free.variant w) p) := by
  intro h
  have a := (detected (p:=p) ((Free.variant w).subgroup_equiv_prod p) h p).2
  rw [(Free.scalar_law w p p).2.1] at a
  exact (by positivity : (0 : ℝ≥0∞) < 1 + w p).ne' a

theorem free_failure (w : Weights) (p : Nat.Primes) :
    ∃ Y : (place (Free.variant w) p).Sub Unit, Y < ⊤ ∧
      ∀ D ∈ (place (Free.variant w) p).C Unit, D ≤ Y := by
  let A := Free.variant w
  refine ⟨(⊤ : (place A p).Sub Unit).map (scalar p),lt_top_iff_ne_top.mpr ?_,
    fun _ h => saturation (p:=p) (A.subgroup_equiv_prod p) p h⟩
  intro e
  have z : defect (place A p).toMeasuredSubmoduleSystem p = 0 := (place A p).rel_eq_zero_of_le e.ge
  exact (by positivity : (0 : ℝ≥0∞) < 1 + w p).ne' (((Free.scalar_law w p p).2.1).symm.trans z)

theorem ruled_out (p : Nat.Primes) : ¬ Seen (place (family 1) p) := by
  intro h
  have z : κ (family 1) p = 0 := (detected (p:=p) ((family 1).subgroup_equiv_prod p) h (other p)).1
  exact zero_ne_one (z.symm.trans ((value 1 p).1.trans ENNReal.coe_one))

end LocalExtensions
