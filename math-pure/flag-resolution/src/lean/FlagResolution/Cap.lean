module

public import FlagResolution.SquareTail

/-! # From a test of reciprocal dimension to a uniform error lower bound -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Design Ladder

/-- The extra condition with z = 0 fixes every single and pair.
    With z = 1 it repeats part of the uniform error requirement. -/
def shorter : Query → Prop
  | .T _ _ _ => False
  | _ => True

structure Fit (P : Law) (D : ℕ) (z ε : ℝ) : Prop where
  cap : P.capped D
  error : P.within (flat Q) ε
  short : ∀ i, shorter i → |P.mean i - flat Q i| ≤ z*ε

def attainable (D : ℕ) (z : ℝ) :=
  {ε : ℝ | ∃ P : Law, Fit P D z ε}

def risk (D : ℕ) (z : ℝ) := sInf (attainable D z)

variable {D : ℕ} {P : Law} {z ε : ℝ}

theorem Fit.nn (fit : Fit P D z ε) : 0 ≤ ε :=
  (abs_nonneg _).trans (fit.error (.A 0))

theorem Fit.znn (fit : Fit P D z ε) : 0 ≤ z*ε :=
  (abs_nonneg _).trans (fit.short (.A 0) trivial)

theorem Fit.price (fit : Fit P D z ε) {v : ℕ → ℝ} {n : ℕ} (g : Mesh v n) :
    1/(D:ℝ) ≤ bill Q v n + ((6*z+1)*size n-1)*ε := by
  have ab := (abs_le.mp (fit.short (.AB 0 0) trivial)).2
  simp [flat,pair] at ab
  have r (i : ℕ) (_ : i ≤ n) : Close P.mean (flat Q) (z*ε) (panel (v i)) := by
    intro j h
    apply fit.short j
    simp only [panel,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> trivial
  have c (i : ℕ) (_ : i < n) :
      P.mean (corner (v i) (v (i+1))) ≤ flat Q (corner (v i) (v (i+1))) + ε := by
    linarith [(abs_le.mp (fit.error (corner (v i) (v (i+1))))).2]
  have e := (inverse_lower fit.cap).trans ((master _ _ _ g.start).trans (estimate g gaussian_neg ab r c))
  unfold size
  linarith

theorem Fit.best_price (fit : Fit P D z ε) (n : ℕ) :
    1/(D:ℝ) ≤ best n + ((6*z+1)*size n-1)*ε := by
  apply sub_le_iff_le_add.mp
  refine le_csInf ⟨_,_,regular n,rfl⟩ ?_
  rintro _ ⟨v,g,rfl⟩
  exact sub_le_iff_le_add.mpr (fit.price g)

theorem Fit.finite (fit : Fit P D z ε) (d : 0 < D) :
    1 ≤ 8 * (6*z+1) * (D:ℝ)^2 * ε := by
  let n := 4*D - 1
  have nd : size n = 4 * (D:ℝ) := by
    unfold size
    exact_mod_cast (by omega : 4*D-1+1=4*D)
  have t := (fit.price (square_mesh n)).trans (add_le_add_left (square_bill n) _)
  rw [nd] at t
  have e : (0:ℝ) < D := by exact_mod_cast d
  field_simp at t
  linarith [mul_nonneg fit.nn e.le]

theorem fit_full (D : ℕ) (e : P.capped D) (u : P.within (flat Q) ε) : Fit P D 1 ε :=
  ⟨e,u,fun i _ => by rw [one_mul]; exact u _⟩

theorem Fit.lower (fit : Fit P D 1 ε) (d : 0 < D) :
    1/(56*(D:ℝ)^2) ≤ ε := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 56*D^2)]
  linarith [fit.finite d]

theorem Fit.anchored (fit : Fit P D 0 ε) (d : 0 < D) :
    1/(8*(D:ℝ)^2) ≤ ε := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 8*D^2)]
  linarith [fit.finite d]

theorem risk_le (fit : Fit P D z ε) : risk D z ≤ ε := by
  have b : BddBelow (attainable D z) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,h⟩
    exact h.nn
  exact csInf_le b ⟨P,fit⟩

theorem risk_lower (d : 0 < D) (pos : 0 ≤ z) (ne : (attainable D z).Nonempty) :
    1/(8*(6*z+1)*(D:ℝ)^2) ≤ risk D z := by
  apply le_csInf ne
  rintro ε ⟨P,e⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 8*(6*z+1)*D^2),mul_comm ε]
  exact e.finite d

end FlagResolution
