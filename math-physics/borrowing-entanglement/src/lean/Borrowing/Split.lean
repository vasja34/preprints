module

public import Borrowing.Pairings
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! A small perturbation of an equal binary input cannot change the local optimum
for any given catalyst except through the two amplitudes themselves. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {n : ℕ} {d : ℝ}

def twoProb (d : ℝ) : Fin 2 → ℝ := ![1/2+d,1/2-d]
def fair : Spectrum 2 :=
  ⟨twoProb 0, by intro j; fin_cases j <;> norm_num [twoProb], by norm_num [Fin.sum_univ_two,twoProb]⟩
def splitPair (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/2) : Spectrum 2 :=
  ⟨twoProb d, by intro j; fin_cases j <;> simp [twoProb] <;> linarith,
    by simp [Fin.sum_univ_two,twoProb]; ring⟩

theorem fair_value (j : Fin 2) : fair j = 1/2 := by fin_cases j <;> norm_num [fair,twoProb]

def twin (w : Catalyst n) (l : Fin n × Fin 2) (d : ℝ) :=
  w l.1 * √(twoProb d l.2)

theorem continuous_twin (w : Catalyst n) (l : Fin n × Fin 2) :
    Continuous (twin w l) := by
  have h : Continuous (fun t => twoProb t l.2) := by
    rcases l with ⟨i,j⟩
    fin_cases j <;> simp [twoProb] <;> fun_prop
  exact continuous_const.mul h.sqrt

theorem fixed_block (w : Catalyst n) (l j : Fin n × Fin 2) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), (twin w l d - productEntry w fair l)^2 ≤ (twin w l d - productEntry w fair j)^2 := by
  by_cases h : productEntry w fair l = productEntry w fair j
  · rw [h]; exact Eventually.of_forall fun _ => le_rfl
  have he : twin w l 0 = productEntry w fair l := rfl
  have h0 : (twin w l 0-productEntry w fair l)^2 < (twin w l 0-productEntry w fair j)^2 := by
    rw [he,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have ht := (continuous_twin w l).continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  exact ((ht.tendsto.sub_const _).pow 2 |>.eventually_lt
    ((ht.tendsto.sub_const _).pow 2) h0).mono fun _ hd => hd.le

def binaryCharge (d : ℝ) :=
    (√(1/2+d)-√(1/2))^2 + (√(1/2-d)-√(1/2))^2

theorem fixed_charge (w : Catalyst n) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (h : ∀ l j, (twin w l d - productEntry w fair l)^2 ≤ (twin w l d - productEntry w fair j)^2) :
    cost w fair (splitPair d hd hd')^2 = binaryCharge d := by
  rw [cost_symm,closest_entry w (splitPair d hd hd') fair h]
  have he (i : Fin n) :
      ∑ j, (productEntry w (splitPair d hd hd') (i,j)-productEntry w fair (i,j))^2 = w i^2*binaryCharge d := by
    simp only [Fin.sum_univ_two,productEntry,fair_value,splitPair,twoProb,binaryCharge,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  simp only [he,← sum_mul,w.unit,one_mul]

theorem charged (w : Catalyst n) (u : ℝ) (hu : 0 < u) :
    ∃ (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1/2), d < u ∧
      cost w fair (splitPair d hd.le hd')^2 = binaryCharge d := by
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ l j,
      (twin w l d - productEntry w fair l)^2 ≤ (twin w l d - productEntry w fair j)^2 :=
    eventually_all.mpr fun l => eventually_all.mpr fun j => fixed_block w l j
  obtain ⟨d,hd,he⟩ := (h.and (Ioo_mem_nhdsGT (lt_min hu (by norm_num : (0:ℝ)<1/2)))).exists
  obtain ⟨ha,hb⟩ := lt_min_iff.mp he.2
  exact ⟨d,he.1,hb.le,ha,fixed_charge w he.1.le hb.le hd⟩


theorem charge_lower (hd : 0 ≤ d) (hd' : d ≤ 1/2) : d^2 ≤ binaryCharge d := by
  let a := √(1/2+d)
  let c := √(1/2-d)
  have ha : a^2 = 1/2+d := sq_sqrt (by positivity)
  have hc : c^2 = 1/2-d := sq_sqrt (by linarith)
  have he : (a+c)*(a-c) = 2*d := by linarith
  have hh : (a+c)^2 ≤ 2 := by linarith [sq_nonneg (a-c)]
  have ht := mul_le_mul_of_nonneg_right hh (sq_nonneg (a-c))
  rw [← mul_pow,he] at ht
  change d^2 ≤ (a-√(1/2))^2+(c-√(1/2))^2
  linarith only [ht,sq_nonneg (a+c-2*√(1/2))]

theorem split_positive (n : ℕ) [NeZero n] (hd : 0 < d) (hd' : d ≤ 1/2) :
    0 < best n fair (splitPair d hd.le hd') := by
  apply lt_of_le_of_ne (best_nonneg _ _)
  intro he
  have hs := (best_zero_iff _ _).mp he.symm
  have h := sum_sorted fair (fun x => x^2)
  rw [hs,sum_sorted (splitPair d hd.le hd') (fun x => x^2)] at h
  simp only [Fin.sum_univ_two,splitPair,fair_value,twoProb,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  linarith only [h,sq_pos_of_pos hd]

end Borrowing
