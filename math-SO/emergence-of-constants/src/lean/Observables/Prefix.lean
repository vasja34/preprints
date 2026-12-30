import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

namespace Observables

def norm (t u x y : ℤ) := x^2 + t*x*y + u*y^2

def disc (t u : ℤ) := 4*u - t^2

def shift (t u x y : ℤ) := norm t u (x+1) y - norm t u x y - 1

theorem trace_shift (t u x y : ℤ) : shift t u x y = 2*x + t*y := by
  unfold shift norm
  ring

theorem row_identity (t u x y : ℤ) :
    4 * norm t u x y = (shift t u x y)^2 + disc t u * y^2 := by
  rw [trace_shift]
  unfold norm disc
  ring

def window (r t u x y : ℤ) : Prop :=
  (shift t u x y)^2 ≤ 4*r^2 ∧ 4*norm t u x y - (shift t u x y)^2 ≤ 4*r^2

theorem window_rows (r t u x y : ℤ) :
    window r t u x y ↔ (2*x+t*y)^2 ≤ 4*r^2 ∧ disc t u * y^2 ≤ 4*r^2 := by
  unfold window
  rw [row_identity, trace_shift]
  simp

def normalized (t u : ℤ) := (t = 0 ∨ t = 1) ∧ 1 ≤ u

theorem positive_disc {t u : ℤ} (h : normalized t u) : 3 ≤ disc t u := by
  unfold disc
  rcases h with ⟨rfl|rfl,h⟩ <;> linarith

theorem disk_in_window (r t u x y : ℤ) (h : normalized t u)
    (hd : norm t u x y ≤ r^2) : window r t u x y := by
  have ht := mul_nonneg (show 0 ≤ disc t u by linarith [positive_disc h]) (sq_nonneg y)
  unfold window
  constructor <;> linarith [row_identity t u x y, sq_nonneg (shift t u x y)]

theorem unseen_axis {r t u x y : ℤ} (h : normalized t u) (large : r^2 < u) :
    window r t u x y ↔ y = 0 ∧ x^2 ≤ r^2 := by
  rw [window_rows]
  have far : 4*r^2 < disc t u := by
    have h' : r^2+1 ≤ u := by omega
    unfold disc
    rcases h.1 with rfl|rfl <;> linarith
  constructor
  · rintro ⟨hx,hy⟩
    have e : y = 0 := by
      by_contra hn
      have q : 1 ≤ y^2 := by
        have : 0 < y^2 := sq_pos_of_ne_zero hn
        omega
      nlinarith [mul_nonneg (show 0 ≤ disc t u by linarith [positive_disc h])
        (sub_nonneg.mpr q)]
    subst y
    exact ⟨rfl, by nlinarith⟩
  · rintro ⟨rfl,hx⟩
    constructor <;> nlinarith

def firstExcess (ex : ℤ → ℤ) (t u : ℤ) :=
  normalized t u ∧ (∀ n, 0 ≤ n → n < u → ex n = 0) ∧ ex u = 2+2*t

theorem same_prefix {r t u v w : ℤ} {a b : ℤ → ℤ}
    (ha : firstExcess a t u) (hb : firstExcess b v w)
    (agree : ∀ n, 0 ≤ n → n ≤ r^2 → a n = b n) :
    (t = v ∧ u = w) ∨ (r^2 < u ∧ r^2 < w) := by
  obtain ⟨⟨ht,hu⟩,za,pa⟩ := ha
  obtain ⟨⟨hv,hw⟩,zb,pb⟩ := hb
  by_cases g : u ≤ r^2
  · have eq : u = w := by
      rcases lt_trichotomy u w with h|h|h
      · specialize zb u (by omega) h
        specialize agree u (by omega) g
        omega
      · exact h
      · specialize za w (by omega) h
        specialize agree w (by omega) (by omega)
        omega
    subst w
    specialize agree u (by omega) g
    exact Or.inl ⟨by omega,rfl⟩
  · right
    by_contra bad
    specialize za w (by omega) (by omega)
    specialize agree w (by omega) (by omega)
    omega

theorem recover_window {r t u v w : ℤ} {a b : ℤ → ℤ}
    (ha : firstExcess a t u) (hb : firstExcess b v w)
    (agree : ∀ n, 0 ≤ n → n ≤ r^2 → a n = b n) (x y : ℤ) :
    (window r t u x y ↔ window r v w x y) ∧
    (window r t u x y → norm t u x y = norm v w x y) := by
  rcases same_prefix ha hb agree with ⟨rfl,rfl⟩|⟨hu,hw⟩
  · simp
  rw [unseen_axis ha.1 hu, unseen_axis hb.1 hw]
  exact ⟨Iff.rfl, fun h => by simp [norm,h.1]⟩

theorem endpoint (r : ℤ) (hr : 1 ≤ r) :
    window r 0 (r^2) 0 1 ∧ ¬window r 0 (r^2+1) 0 1 ∧
    (∀ x y, norm 0 (r^2) x y < r^2 → y = 0) ∧
    (∀ x y, norm 0 (r^2+1) x y < r^2 → y = 0) := by
  have pos : 1 ≤ r^2 := by nlinarith
  have m : ∀ u x y : ℤ, r^2 ≤ u → norm 0 u x y < r^2 → y = 0 := by
    intro u x y hu hx
    by_contra hn
    have ip : 1 ≤ y^2 := by
      have := sq_pos_of_ne_zero hn
      omega
    unfold norm at hx
    nlinarith [mul_nonneg (show 0 ≤ u by omega) (sub_nonneg.mpr ip)]
  rw [window_rows, window_rows]
  refine ⟨⟨?_,?_⟩,?_,fun x y => m _ x y le_rfl,fun x y => m _ x y (by omega)⟩
  all_goals simp [disc]
  nlinarith

end Observables
