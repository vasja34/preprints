import NoisyTomography.Pencil

/-! A test which uses the readings alone. A failed positivity test sends us right. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

namespace Bench

def above (y : Three) (t : ℝ) :=
  (pencil y t).PosDef ∧ moment (pencil y t)⁻¹ ≤ t

def bisect (y : Three) : ℕ → ℝ × ℝ
  | 0 => (0,cap y)
  | n+1 =>
    let p := bisect y n
    let t := (p.1+p.2)/2
    open Classical in if above y t then (p.1,t) else (t,p.2)

variable {t : ℝ} {X : Form OneMode} {y : Three}

theorem pencil_gap (hx : Fits list 1 y X) (p : (pencil y t).PosDef) :
    gap (pencil y t)⁻¹ X = 2*(t-moment X)*(moment X - moment (pencil y t)⁻¹) := by
  rw [gap,nonsing_inv_nonsing_inv _ (det_unit p),← at_root hx,Matrix.mul_sub,trace_sub,
    moment_trace (symmetric p.inv),moment_trace (symmetric hx.1)]
  ring

theorem comparison (hx : Fits list 1 y X) : above y t ↔ moment X ≤ t := by
  constructor
  · rintro ⟨p,u⟩
    have b := gap_nonneg p.inv hx.1
    rw [pencil_gap hx p] at b
    by_contra! bad
    exact b.not_gt (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  · intro ht
    have w : (pencil y (moment X)).PosDef := by rw [at_root hx]; exact hx.1.inv
    have p := pencil_rises y ht w
    refine ⟨p,?_⟩
    rcases ht.eq_or_lt with eq|lt
    · rw [← eq,at_root hx,nonsing_inv_nonsing_inv _ (det_unit hx.1)]
    have b := gap_nonneg p.inv hx.1
    rw [pencil_gap hx p] at b
    linarith only [lt,nonneg_of_mul_nonneg_right b
      (show 0 < 2*(t-moment X) by linarith)]

theorem encloses (hx : Fits list 1 y X) (n : ℕ) :
    (bisect y n).1 < moment X ∧ moment X ≤ (bisect y n).2 ∧
    (bisect y n).2 ≤ cap y ∧ (bisect y n).2 - (bisect y n).1 = cap y / 2^n := by
  induction n with
  | zero => simpa [bisect] using And.intro (moment_pos hx.1) (start_cap hx)
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [bisect,pow_succ,show cap y / (2^n*2) = cap y /2^n / 2 by ring,comparison hx]
    split <;> dsimp <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem high_error (hx : Fits list 1 y X) (ht : moment X ≤ t) (hc : t ≤ cap y) :
    froSq ((pencil y t)⁻¹-X) ≤ 8 * cap y ^ 3 * (t-moment X) := by
  obtain ⟨p,u⟩ := (comparison hx).mpr ht
  have a := trace_le hx.1
  have b := trace_le p.inv
  have c := moment_pos p.inv
  have m := moment_pos hx.1
  have d := gap_lower p.inv hx.1
  have h := gap_nonneg p.inv hx.1
  have g : gap (pencil y t)⁻¹ X ≤ 2*(t-moment X)*cap y := by
    rw [pencil_gap hx p]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have cp : 0 < cap y := by linarith
  calc
    _ ≤ trace (pencil y t)⁻¹ * trace X * gap (pencil y t)⁻¹ X := d
    _ ≤ (2*cap y)*(2*cap y)*(2*(t-moment X)*cap y) := by
      exact mul_le_mul (mul_le_mul (by linarith) (by linarith)
        hx.1.posSemidef.trace_nonneg (by positivity)) g h (by positivity)
    _ = _ := by ring

theorem bracket_error (hx : Fits list 1 y X) (n : ℕ) :
    (pencil y (bisect y n).2).PosDef ∧
    froSq ((pencil y (bisect y n).2)⁻¹-X) ≤ 8 * cap y ^ 4 / 2^n := by
  obtain ⟨a,b,c,d⟩ := encloses hx n
  have cp := lt_of_lt_of_le (moment_pos hx.1) (start_cap hx)
  refine ⟨((comparison hx).mpr b).1,(high_error hx b c).trans ?_⟩
  calc
    _ ≤ 8*cap y^3*(cap y/2^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

end Bench
end NoisyTomography
