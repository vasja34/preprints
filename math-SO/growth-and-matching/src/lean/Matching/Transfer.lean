import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

namespace Matching
open Filter Topology

/-- eq:ends|Signed discrepancy on a matched row -/
def residual (A D : ℝ → ℝ) (s t : ℝ) := D t - A s

/-- thm:transfer|Cancellation at the same count even at a jump -/
theorem cancel (A D : ℝ → ℝ) (s r t : ℝ) :
    residual A D s t - residual A D r t = A r - A s := by
  unfold residual
  ring

/-- thm:transfer|A vanishing displacement transfers a matched residual -/
theorem shift {A D : ℝ → ℝ} {s r t : ℕ → ℝ} (L : ℝ)
    (hl : ∀ᶠ i in atTop, |A (s i) - A (r i)| ≤ L * |s i - r i|)
    (hd : Tendsto (fun i => s i - r i) atTop (𝓝 0)) :
    Tendsto (fun i => residual A D (s i) (t i)) atTop (𝓝 0) ↔
    Tendsto (fun i => residual A D (r i) (t i)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => L * |s i - r i|) atTop (𝓝 0) := by
    simpa using hd.abs.const_mul L
  have ha : Tendsto (fun i => A (s i) - A (r i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hh.neg) hh
      (hl.mono fun _ h => (abs_le.mp h).1) (hl.mono fun _ h => (abs_le.mp h).2)
  unfold residual
  constructor
  · intro h
    simpa only [sub_add_sub_cancel, zero_add] using h.add ha
  · intro h
    simpa only [sub_sub_sub_cancel_right, sub_zero] using h.sub ha

/-- thm:transfer|A zero limit survives bijective reindexing -/
theorem reindex (v : ℕ → ℝ) (p : Equiv.Perm ℕ) :
    Tendsto (fun i => v (p i)) atTop (𝓝 0) ↔ Tendsto v atTop (𝓝 0) := by
  have e (q : Equiv.Perm ℕ) : Tendsto q atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact q.injective.tendsto_cofinite
  constructor
  · intro h
    simpa [Function.comp_def] using h.comp (e p.symm)
  · intro h
    exact h.comp (e p)

/-- thm:transfer|Universal implication for a family of alphabets -/
def identifies {α : Type} (pass law : α → Prop) := ∀ a, pass a → law a

/-- thm:transfer|Pointwise equivalence transfers universal recovery -/
theorem transport {α : Type} {p q law : α → Prop} (e : ∀ a, p a ↔ q a) :
    identifies p law ↔ identifies q law := by simp only [identifies,e]

/-- thm:main|One bad alphabet refutes identification -/
theorem failure {α : Type} {p law : α → Prop} {a : α} (hp : p a) (hn : ¬law a) :
    ¬identifies p law := fun h => hn (h a hp)

/-- eq:bracket|One-sided bracketing without continuity of the count -/
theorem bracket {D : ℝ → ℝ} {ν u z v : ℝ} (m : Monotone (fun x => D x + ν*x))
    (l : u ≤ z) (r : z ≤ v) :
    D u - ν*(z-u) ≤ D z ∧ D z ≤ D v + ν*(v-z) := by
  have h := m l
  have k := m r
  dsimp only at h k
  constructor <;> linarith

/-- eq:pin|Pinning a point between two comparison levels -/
theorem pin {D : ℝ → ℝ} {ν u z v a e h : ℝ} (m : Monotone (fun x => D x + ν*x))
    (l : u ≤ z) (r : z ≤ v) (p : 0 ≤ ν) (w : v-u ≤ h)
    (left : |D u - a| ≤ e) (right : |D v - a| ≤ e) :
    |D z - a| ≤ e + ν*h := by
  obtain ⟨hl,hr⟩ := bracket m l r
  rw [abs_le] at left right ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show z-u ≤ h by linarith) p]
  · linarith [mul_le_mul_of_nonneg_left (show v-z ≤ h by linarith) p]

/-- eq:pin|Two pins and an adjacent input compare the levels -/
theorem adjacent {a b u v e d : ℝ} (ha : |a-u| ≤ e) (hb : |b-v| ≤ e)
    (hn : |u-v| ≤ d) : |a-b| ≤ 2*e+d := by
  rw [abs_le] at *
  constructor <;> linarith

end Matching
