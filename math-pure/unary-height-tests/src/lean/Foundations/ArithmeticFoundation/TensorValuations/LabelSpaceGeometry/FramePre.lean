-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.LoadBox

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

namespace AddSelfDivTwoLeEdivOfMulLeTheory

variable {g κ h s : ℕ}

def toFunInvFun (e : MeasureProdCondition g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def algebraMapIdentity (e : MvPolynomialMatrix κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def framePre (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem frame_pre_iff_mul {p : ℤ × ℤ} :
    p ∈ framePre κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [framePre, mem_Icc, Prod.le_def]

theorem dist_le_mul_frame_pre {p q : ℤ × ℤ} (hp : p ∈ framePre κ) (hq : q ∈ framePre κ) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) ≤ 4 * κ := by
  rw [frame_pre_iff_mul] at hp hq
  have := dist_le_m (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem frame_pre_membership (e : MvPolynomialMatrix κ) : algebraMapIdentity e ∈ framePre κ := by
  have := e.2.2.2
  simp only [frame_pre_iff_mul, algebraMapIdentity]
  split_ifs <;> omega

theorem dist_identity_frame_pre (i : Fin 2) (j : Fin κ) : dist (surjectiveIffValuation (algebraMapIdentity (i, true, j))) (surjectiveIffValuation (algebraMapIdentity (i, false, j))) = κ := by
  refine dist_eq_m ?_ ?_
  · simp [algebraMapIdentity]
  · simp only [algebraMapIdentity, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem box_mem_frame_pre (hs : s < h) (e : MeasureProdCondition (κ * h)) : box h s (toFunInvFun e) ∈ framePre κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [frame_pre_iff_mul]
  refine ⟨⟨m_bound_load_box hh ?_, m_bound_load_box hh ?_⟩, m_bound_label_space_geometry hs ?_, m_bound_label_space_geometry hs ?_⟩ <;> simp only [toFunInvFun, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem add_one_mul_abs_le (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |evalEqUniv h s t - m| ≤ 1 := by
  have hlowImpl : m ≤ evalEqUniv h s t := m_bound_load_box (by omega) h₁
  have hupImpl : evalEqUniv h s t ≤ m + 1 := m_bound_label_space_geometry hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem dist_le_one_frame_pre (hs : s < h) (e : MvPolynomialMatrix (κ * h)) :
    dist (surjectiveIffValuation (box h s (toFunInvFun (lastInProof e)))) (surjectiveIffValuation (algebraMapIdentity (existsTop e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have hlowImpl : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have hupImpl : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, dirFramePre, hbase⟩ : ∃ a : ℤ,
      toFunInvFun (lastInProof (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      algebraMapIdentity (existsTop (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [toFunInvFun, lastInProof], rfl⟩
  have := dist_le_m (p := box h s (toFunInvFun (lastInProof (i, c, j)))) (q := algebraMapIdentity (existsTop (i, c, j))) (m := 1)
    (add_one_mul_abs_le hs ?_ ?_) (add_one_mul_abs_le hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [dirFramePre, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end AddSelfDivTwoLeEdivOfMulLeTheory

end GridTensorNetworks

end ArithmeticProofFramework
