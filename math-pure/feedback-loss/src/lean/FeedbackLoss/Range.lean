module

public import FeedbackLoss.Cards

@[expose] public section
noncomputable section
namespace FeedbackLoss


def core_mass (A : Table) := A 1 1 + A 1 2 + A 2 1 + A 2 2

def cross (A : Table) := ∑ i, score i * credit A i

theorem row_center {A : Table} (a : calibrated A) :
    credit A 0 + credit A 1 + credit A 2 + credit A 3 = 0 := by
  have c := a.2.2
  norm_num [credit, score, Fin.sum_univ_four]
  have e := c 0; have f := c 1; have g := c 2; have h := c 3
  norm_num [count, Fin.sum_univ_four] at e f g h
  linarith

theorem cross_sign {A : Table} (a : calibrated A) (p : prefixes A) :
    0 ≤ cross A := by
  norm_num [cross, Fin.sum_univ_four, score]
  linarith only [row_center a, p.1, p.2.1, p.2.2]

theorem core_floor {A : Table} (a : calibrated A) : 24 ≤ core_mass A := by
  have e := a.2.1 1; have f := a.2.1 2; have g := a.2.2 0; have h := a.2.2 3
  norm_num [count, Fin.sum_univ_four] at e f g h
  unfold core_mass
  linarith only [e,f,g,h,a.1 0 0,a.1 0 3,a.1 3 0,a.1 3 3]

theorem mass_bound {A : Table} (a : calibrated A) :
    3 * drift A + cross A + 4 * core_mass A ≤ 432 := by
  have e := a.2.1 0; have f := a.2.1 1; have g := a.2.1 2; have h := a.2.1 3
  norm_num [count, Fin.sum_univ_four] at e f g h
  norm_num [drift,cross,credit,score,core_mass,Fin.sum_univ_four]
  linarith only [e,f,g,h,a.1 1 1,a.1 2 2]

theorem ceiling {A : Table} (a : calibrated A) (p : prefixes A) : drift A ≤ 112 := by
  linarith only [mass_bound a, cross_sign a p, core_floor a]

theorem triangle {A : Table} (a : calibrated A) : drift A ≤ 144 := by
  have e := a.2.1 0; have f := a.2.1 1; have g := a.2.1 2; have h := a.2.1 3
  have i := a.2.2 0; have j := a.2.2 1; have k := a.2.2 2; have l := a.2.2 3
  norm_num [count, Fin.sum_univ_four] at e f g h i j k l
  norm_num [drift,score,Fin.sum_univ_four]
  linarith only [e,f,g,h,i,j,k,l,
    a.1 0 0,
    a.1 0 1,
    a.1 0 2,
    a.1 0 3,
    a.1 1 0,
    a.1 1 1,
    a.1 1 2,
    a.1 1 3,
    a.1 2 0,
    a.1 2 1,
    a.1 2 2,
    a.1 2 3,
    a.1 3 0,
    a.1 3 1,
    a.1 3 2,
    a.1 3 3]

theorem drift_nonneg {A : Table} (a : calibrated A) : 0 ≤ drift A := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (a.1 i j))

theorem marked_interval (r : ℝ) :
    (∃ A : Table, calibrated A ∧ prefixes A ∧ drift A / 144 = r) ↔
      0 ≤ r ∧ r ≤ 7 / 9 := by
  constructor
  · rintro ⟨A, a, p, rfl⟩
    constructor <;> linarith [drift_nonneg a, ceiling a p]
  · rintro ⟨lo,hi⟩
    have x : 0 ≤ 9*r/7 := by linarith
    have y : 9*r/7 ≤ 1 := by linarith
    refine ⟨mix diagonal extreme (9*r/7), mix_law base_law.1 deck_law x y,
      mix_prefix base_law.2.1 deck_prefix x y, ?_⟩
    rw [mix_drift, base_law.2.2, deck_drift]
    ring

theorem scalar_interval (r : ℝ) :
    (∃ A : Table, calibrated A ∧ drift A / 144 = r) ↔ 0 ≤ r ∧ r ≤ 1 := by
  constructor
  · rintro ⟨A, a, rfl⟩
    constructor <;> linarith [drift_nonneg a, triangle a]
  · rintro ⟨lo,hi⟩
    refine ⟨mix diagonal reversed r, mix_law base_law.1 reverse_law.1 lo hi, ?_⟩
    rw [mix_drift, base_law.2.2, reverse_law.2.2]
    ring


theorem equalities {A : Table} (a : calibrated A) (p : prefixes A) (maximal : drift A = 112) :
    cross A = 0 ∧ core_mass A = 24 := by
  have c := core_floor a
  have m := mass_bound a
  have x := cross_sign a p
  constructor <;> linarith

theorem zero_credits {A : Table} (a : calibrated A) (p : prefixes A) (x : cross A = 0) :
    ∀ i, credit A i = 0 := by
  norm_num [cross,score,Fin.sum_univ_four] at x
  intro i
  fin_cases i <;> norm_num <;> linarith only [row_center a, p.1, p.2.1, p.2.2,x]

theorem no_corners {A : Table} (a : calibrated A) (inner : core_mass A = 24) :
    A 0 0 = 0 ∧ A 0 3 = 0 ∧ A 3 0 = 0 ∧ A 3 3 = 0 := by
  have e := a.2.1 1; have f := a.2.1 2; have g := a.2.2 0; have h := a.2.2 3
  norm_num [count, Fin.sum_univ_four] at e f g h
  unfold core_mass at inner
  repeat' first | constructor | linarith only [e,f,g,h,inner,a.1 0 0,a.1 0 3,a.1 3 0,a.1 3 3]

theorem opposite_inner {A : Table} (a : calibrated A) (bound : drift A = 112)
    (x : cross A = 0) (inner : core_mass A = 24) : A 1 1 = 0 ∧ A 2 2 = 0 := by
  have e := a.2.1 0; have f := a.2.1 1; have g := a.2.1 2; have h := a.2.1 3
  norm_num [count, Fin.sum_univ_four] at e f g h
  norm_num [drift,cross,credit,score,core_mass,Fin.sum_univ_four] at bound x inner
  constructor <;> linarith only [e,f,g,h,bound,x,inner,a.1 1 1,a.1 2 2]

set_option maxHeartbeats 900000 in
theorem forced_table {A : Table} (a : calibrated A) (p : prefixes A)
    (bound : drift A = 112) : A = extreme := by
  obtain ⟨x,inner⟩ := equalities a p bound
  obtain ⟨h00,h03,h30,h33⟩ := no_corners a inner
  obtain ⟨h11,h22⟩ := opposite_inner a bound x inner
  have hz := zero_credits a p x
  have u := hz 0; have v := hz 1; have w := hz 2; have z := hz 3
  have i0 := a.2.1 0; have i1 := a.2.1 1; have i2 := a.2.1 2; have i3 := a.2.1 3
  have j1 := a.2.2 1; have j2 := a.2.2 2
  norm_num [credit, score, count, Fin.sum_univ_four] at u v w z i0 i1 i2 i3 j1 j2
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [extreme] <;>
    linarith only [h00,h03,h30,h33,h11,h22,u,v,w,z,i0,i1,i2,i3,j1,j2]

end FeedbackLoss
