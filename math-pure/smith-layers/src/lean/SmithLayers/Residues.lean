module

public import SmithLayers.KernelMaximum

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Measure Matrix
variable {B E : Type} [Fintype B] (p : Nat.Primes) (M : Matrix E B ℤ)

abbrev Fix (k : ℕ) (M : Matrix E B ℤ) := (asHom M (ZMod k)).ker

def reduce (k : ℕ) (x : E → ℤ) : E → ZMod k := fun i => x i
def reps {k : ℕ} (x : E → ZMod k) : E → ℤ := fun i => (x i).cast

theorem rep {k : ℕ} (x : E → ZMod k) : reduce k (reps x) = x :=
  funext fun i => ZMod.intCast_zmod_cast (x i)

theorem vanishes (k : ℕ) (x : E → ℤ) :
    reduce k x = 0 ↔ ∃ u, x = (k : ℤ) • u := by
  simp only [funext_iff,reduce,Pi.zero_apply,ZMod.intCast_zmod_eq_zero_iff_dvd,
    dvd_def,zsmul_eq_mul]
  exact Classical.skolem

theorem sum_red (k : ℕ) (x y : E → ℤ) :
    reduce k (x+y) = reduce k x + reduce k y := by ext; simp [reduce]

theorem agree {k : ℕ} {x y : E → ℤ} :
    reduce k x = reduce k y ↔ ∃ u, x = y + (k : ℤ) • u := by
  rw [← sub_eq_zero, ← show reduce k (x-y) = reduce k x - reduce k y by ext; simp [reduce],
    vanishes]
  simp only [sub_eq_iff_eq_add']

theorem reduction_action (k : ℕ) (x : B → ℤ) :
    act M (reduce k x) = reduce k (M.mulVec x) := by
  funext i
  simp [act,reduce,mulVec,dotProduct]

theorem divide_eq {x : B → ZMod p.val} (t : act M x = 0) :
    ∃ y, M.mulVec (reps x) = (p.val : ℤ) • y := by
  rw [← vanishes,← reduction_action,rep,t]

theorem cancel_p {x y : E → ℤ} (e : (p.val : ℤ) • x = (p.val : ℤ) • y) : x = y := by
  funext i
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr p.2.ne_zero) (congrFun e i)

end SmithLayers.Controls
