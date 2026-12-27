module

public import FourChannels.Entries

@[expose] public section
noncomputable section

/-! Complete positivity is tested against arbitrary finite ancillas. -/

namespace FourChannels
open scoped MatrixOrder ComplexOrder
open Matrix Finset

variable {D : Type} [Fintype D] [DecidableEq D] {T : Table D}

def Kraus (T : Table D) (K : D × D → Matrix D D ℂ) : Prop :=
  ∀ a b i j, T ⟨a,b,i,j⟩ = ∑ r, K r a i * star (K r b j)

theorem pos_iff_kraus (T : Table D) :
    (choi T).PosSemidef ↔ ∃ K, Kraus T K := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    refine ⟨fun r => Matrix.of fun a i => star (B r (i,a)), ?_⟩
    intro a b i j
    change choi T (i,a) (j,b) = _
    rw [hB]
    simp [star_eq_conjTranspose, Matrix.mul_apply]
  · rintro ⟨K,hK⟩
    let B : Matrix (D × D) (D × D) ℂ := Matrix.of fun x r => K r x.2 x.1
    have e : choi T = B * Bᴴ := by
      ext x y : 1
      simp only [choi, of_apply, Matrix.mul_apply, conjTranspose_apply, B, hK _ _ _ _]
    rw [e]
    exact posSemidef_self_mul_conjTranspose B

def amplify (T : Table D) {R : Type} (X : Matrix (R × D) (R × D) ℂ) :
    Matrix (R × D) (R × D) ℂ :=
  Matrix.of fun r s => operate T
    (Matrix.of fun i j => X (r.1,i) (s.1,j)) r.2 s.2

def CP (T : Table D) : Prop :=
  ∀ (R : Type) [Fintype R] (X : Matrix (R × D) (R × D) ℂ),
    X.PosSemidef → (amplify T X).PosSemidef

theorem cp_iff_choi (T : Table D) : CP T ↔ (choi T).PosSemidef := by
  constructor
  · intro h
    let v : D × D → ℂ := fun x => if x.1 = x.2 then 1 else 0
    have e : amplify T (vecMulVec v (star v)) = choi T := by
      ext r s : 1
      simp [choi, amplify, operate_entry, v, vecMulVec_apply]
    rw [← e]
    exact h D _ (posSemidef_vecMulVec_self_star v)
  · intro h R _ X hx
    classical
    obtain ⟨K,hK⟩ := (pos_iff_kraus T).mp h
    let B (r : D × D) : Matrix (R × D) (R × D) ℂ :=
      Matrix.of fun x y => if x.1 = y.1 then K r x.2 y.2 else 0
    have e : amplify T X = ∑ r, B r * X * (B r)ᴴ := by
      ext u v : 1
      simp only [amplify, operate_entry, of_apply, hK _ _ _ _, sum_mul, Matrix.sum_apply]
      rw [sum_comm]
      simp_rw [show ∀ (j : D), (∑ i, ∑ r, K r u.2 i * star (K r v.2 j) * X (u.1,i) (v.1,j)) =
          ∑ r, ∑ i, K r u.2 i * star (K r v.2 j) * X (u.1,i) (v.1,j) from fun _ => sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      simp [Matrix.mul_apply, B, Fintype.sum_prod_type, sum_mul, mul_right_comm]
    rw [e, ← Matrix.nonneg_iff_posSemidef]
    exact sum_nonneg fun r _ => (hx.mul_mul_conjTranspose_same (B r)).nonneg

theorem channel_iff (T : Table D) :
    Channel T ↔ CP T ∧ ∀ X, (operate T X).trace = X.trace := by
  rw [cp_iff_choi, ← tp_iff_trace]
  exact ⟨fun h => ⟨h.positive,h.trace⟩, fun h => ⟨h.1,h.2⟩⟩

namespace Channel

variable (h : Channel T)
include h

theorem gram : ∃ K : D × D → Matrix D D ℂ, Kraus T K ∧
    ∀ a i, T (.diag a i) = ((∑ r, ‖K r a i‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨K,hK⟩ := (pos_iff_kraus T).mp h.positive
  refine ⟨K,hK,fun a i => ?_⟩
  simp [Quad.diag, hK _ _ _ _, Complex.mul_conj']

theorem diagonal (a i : D) : T (.diag a i) = (‖T (.diag a i)‖ : ℂ) := by
  obtain ⟨K,_,hD⟩ := h.gram
  rw [hD, Complex.norm_of_nonneg (by positivity)]

theorem total (i : D) : ∑ a, ‖T (.diag a i)‖ = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [← h.diagonal]
  simpa [Quad.diag] using h.trace i i

theorem minor (a b i j : D) :
    ‖T ⟨a,b,i,j⟩‖ ^ 2 ≤ ‖T (.diag a i)‖ * ‖T (.diag b j)‖ := by
  obtain ⟨K,hK,hD⟩ := h.gram
  rw [hD, hD, Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity), hK]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul, norm_star]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem diag_le (a i : D) : ‖T (.diag a i)‖ ≤ 1 :=
  (single_le_sum (f := fun x => ‖T (.diag x i)‖) (fun _ _ => norm_nonneg _)
    (mem_univ a)).trans (h.total i).le

theorem row_le (a b i j : D) : ‖T ⟨a,b,i,j⟩‖ ^ 2 ≤ ‖T (.diag a i)‖ :=
  (h.minor a b i j).trans (mul_le_of_le_one_right (norm_nonneg _) (h.diag_le b j))

theorem bounded (x : Quad D) : ‖T x‖ ≤ 1 := by
  have b : ‖T x‖ ^ 2 ≤ 1 := (h.row_le x.a x.b x.i x.j).trans (h.diag_le x.a x.i)
  nlinarith

theorem large (i : D) : ∃ a, (Fintype.card D : ℝ)⁻¹ ≤ ‖T (.diag a i)‖ := by
  let : Nonempty D := ⟨i⟩
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  have e : (∑ _ : D, (Fintype.card D : ℝ)⁻¹) ≤ ∑ a, ‖T (.diag a i)‖ := by
    rw [h.total]
    simp [hd]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty e
  exact ⟨a,ha⟩

end Channel
end FourChannels
