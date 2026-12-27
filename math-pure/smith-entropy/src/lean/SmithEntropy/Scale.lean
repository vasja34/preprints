module

public import SmithEntropy.Region

@[expose] public section
noncomputable section

/-! Keep the ratio fixed using dimensions a(m+1) and b(m+1). Each rank has an explicit simultaneous approximation. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}

def rank (a b m : ℕ) := a * (m+1) + b * (m+1)
def room (a b m : ℕ) := min (a * (m+1)) (b * (m+1))
def bound (a b m : ℕ) := cap (a * (m+1)) (b * (m+1))

variable {c : Query → ℝ} {L : Prime → ℝ}

theorem rank_pos (ha : 0 < a) (m : ℕ) : 0 < rank a b m := by
  unfold rank; positivity

theorem rank_cast (a b m : ℕ) :
    (rank a b m : ℝ) = ((a:ℝ)+b) * ((m:ℝ)+1) := by unfold rank; push_cast;ring

theorem scale_theta (a b m : ℕ) :
    theta (a*(m+1)) (b*(m+1)) = theta a b := by
  unfold theta
  push_cast
  rw [←add_mul,mul_div_mul_right _ _ (by positivity)]

theorem scale_rho (a b m : ℕ) :
    (room a b m : ℝ) / rank a b m = rho a b := by
  have e : room a b m = min a b * (m+1) := by
    rcases le_total a b with h|h
    · rw [room,min_eq_left (Nat.mul_le_mul_right _ h),min_eq_left h]
    · rw [room,min_eq_right (Nat.mul_le_mul_right _ h),min_eq_right h]
  rw [e,rank_cast,Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_div_mul_right _ _ (by positivity)]
  rfl

theorem scaled_cap (ha : 0 < a) (hb : 0 < b) (m : ℕ) {d : ℕ} (hd : 0 < d) :
    d ≤ bound a b m ↔ log d / (rank a b m : ℝ) ≤ 2 * binEntropy (theta a b) := by
  rw [bound,below_cap (by positivity) (by positivity) hd, ←scale_theta a b m,theta,rank,Nat.cast_add]

theorem schedule (ha : 0 < a) (hb : 0 < b) (h : Region a b c L) (m : ℕ) :
    Valid (bound a b m) (room a b m) (solve (rank a b m) c L) := by
  have pos : (0:ℝ) < rank a b m := by exact_mod_cast (rank_pos (b:=b) ha m)
  refine ⟨fun q => (h.close_at _ q).2.trans (max_le ?_ ?_),
    fun p _ _ k => fill_down (h.base_down _ p) _ k, fun s => ?_⟩
  · exact le_min (Nat.mul_pos ha (Nat.succ_pos _)) (Nat.mul_pos hb (Nat.succ_pos _))
  · apply Nat.floor_le_of_le
    have z := h.width q
    rw [← scale_rho a b m,le_div_iff₀ pos,mul_comm] at z
    exact z
  · rw [scaled_cap ha hb m (cost_pos _ _),div_le_iff₀ pos,mul_comm]
    exact h.budget_on _ _

theorem finite_accuracy (ha : 0 < a) (hb : 0 < b) (h : Region a b c L) (m : ℕ) :
    let N := rank a b m
    let x := solve N c L
    let d := order (bound a b m) x
    Valid (bound a b m) (room a b m) x ∧
    (∀ p : Prime, d.factorization p.val = ⌊(N:ℝ) * L p⌋₊) ∧
    (∀ q, |(x q:ℝ) / N - c q| ≤ 1 / N) ∧
    (∀ p : Prime, |(d.factorization p.val:ℝ) / N - L p| ≤ 1 / N) := by
  have ok := schedule ha hb h m
  refine ⟨ok,h.value _ ok,h.close_layer (rank_pos ha m),fun p => ?_⟩
  rw [h.value _ ok p]
  exact rounding_error (rank_pos ha _) (h.positive _) le_rfl (le_max_right _ _)

end SmithEntropy.Escape
