import Observations.Conflict

/-! The particular balanced witness in the paper. In contrast, onset
in Restriction is enough when the depth is left open. -/
namespace Observations

def balanced (m : Nat) : Tree := .fork (.leaf (m/2)) (.leaf (m-m/2))

variable {m t : Nat}

theorem balanced_plan (hm : 2 ≤ m) (h : m+2 ≤ 2^t) :
    Plan m m (m+2) t (balanced m) := by
  cases t with
  | zero => rw [Nat.pow_zero] at h; omega
  | succ t =>
    rw [Nat.pow_succ] at h
    have a : Plan m (m/2) (m/2+1) t (.leaf (m/2)) :=
      .leaf (by omega) (by omega) (Nat.le_refl _) (by omega)
    have b : Plan m (m-m/2) (m-m/2+1) t (.leaf (m-m/2)) :=
      .leaf (by omega) (by omega) (Nat.le_refl _) (by omega)
    have w : Plan m (m/2+(m-m/2)) (m+2) (t+1) (balanced m) := .fork a b (by omega)
    rw [show m/2+(m-m/2)=m by omega] at w
    exact w

theorem reads_balanced {α : Type} (M : Menu α) (hm : 2 ≤ m) (x : Obj α) :
    Yes M m (compile (balanced m)) x ↔ Spells M m m x :=
  compile_read (balanced_plan hm (slots_big (m+1))) M x

end Observations
