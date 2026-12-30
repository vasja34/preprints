import SplitArithmetic.Equivalence

/-! The decoder sees two numbers and a finite list of yes or no answers.
Everything else in its arguments is a public bound or a search variable. -/
namespace SplitArithmetic

def asked (m H k r : ℤ) := 0 < k ∧ k ≤ H ∧ 0 ≤ r ∧ r < m*k

def lastRow (m H : ℤ) (answer : ℤ → ℤ → Prop) (k r : ℤ) :=
  asked m H k r ∧ answer r k ∧ ∀ j s, asked m H j s → answer s j → j ≤ k

def rebuild (N J k r : ℤ) : Op :=
  ⟨J-1-N-r,k,((J-1-N-r)*r-N)/k,r⟩

def budget (m H : ℕ) := ∑ i ∈ Finset.range H, (Finset.range (m*(i+1))).card

theorem charge (m H : ℕ) : budget m H = m*H*(H+1)/2 := by
  apply Nat.eq_div_of_mul_eq_right (by decide)
  unfold budget
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, Finset.card_range, mul_add 2, ih]
    ring

variable {m H : ℤ} {T : Op}
variable {answer : ℤ → ℤ → Prop}

theorem tag_limit {k r : ℤ} (h : T.b ≠ 0) (y : shifted m T r k) :
    k ≤ |T.b| :=
  Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr ((shift_arithmetic _ _ _ _).mp y).1)

theorem tag_seen (m : ℤ) (T : Op) :
    shifted m T (T.d % (m*|T.b|)) |T.b| := by
  rw [shift_arithmetic]
  exact ⟨(abs_dvd _ _).mpr (dvd_refl _), T.d / (m*|T.b|),
    by have := Int.emod_add_mul_ediv T.d (m*|T.b|); omega⟩

theorem top_answer (p : 0 < m) (b : T.b ≠ 0) (h : |T.b| ≤ H)
    (data : ∀ r k, asked m H k r → (answer r k ↔ shifted m T r k)) (k r : ℤ) :
    lastRow m H answer k r ↔ k = |T.b| ∧ r = T.d % (m*|T.b|) := by
  have pm := mul_pos p (abs_pos.mpr b)
  have a : asked m H |T.b| (T.d % (m*|T.b|)) :=
    ⟨abs_pos.mpr b,h,Int.emod_nonneg _ pm.ne',Int.emod_lt_of_pos _ pm⟩
  have y := (data _ _ a).mpr (tag_seen m T)
  constructor
  · rintro ⟨q,w,j⟩
    have u := (data _ _ q).mp w
    have e := le_antisymm (tag_limit b u) (j _ _ a y)
    subst k
    have g := Int.modEq_iff_dvd.mpr ((shift_arithmetic _ _ _ _).mp u).2
    exact ⟨rfl,(Int.emod_eq_of_lt q.2.2.1 q.2.2.2).symm.trans g⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨a,y,fun _ _ w z => tag_limit b ((data _ _ w).mp z)⟩

theorem normalized (b : T.b ≠ 0) (t : permitted m T)
    {N J k r : ℤ} (n : N = readings T 0 1) (j : J = readings T 1 1)
    (x : k = |T.b|) (y : r = T.d % (m*|T.b|)) :
    k ∣ (J-1-N-r)*r-N ∧ conjugate m T (rebuild N J k r) ∧ permitted m (rebuild N J k r) := by
  have tr : J-1-N = trace T := by rw [j,n,(read_invariants T).2]
  have dt : N = det T := n.trans (read_invariants T).1
  have same : m*k ∣ T.d-r := by rw [x,y]; exact ((shift_arithmetic _ _ _ _).mp (tag_seen m T)).2
  have d : k ∣ T.d-r := dvd_trans (dvd_mul_left k m) same
  have e : k ∣ (J-1-N-r)*r-N := by
    have w : k ∣ T.b := by rw [x, abs_dvd]
    have l : (J-1-N-r)*r-N = (T.d-r)*(r-T.a) + T.b*T.c := by
      rw [tr,dt,det,trace]; ring
    rw [l]
    exact dvd_add (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_left w _)
  have g : sameTag m T (rebuild N J k r) := by
    have u := dvd_neg.mpr same
    rw [neg_sub, x] at u
    refine ⟨by simp [rebuild,x], ?_⟩
    change m*T.b ∣ r-T.d
    rcases le_total 0 T.b with s | s
    · rwa [abs_of_nonneg s] at u
    rwa [abs_of_nonpos s, mul_neg, neg_dvd] at u
  have rds : readings T = readings (rebuild N J k r) := by
    apply (same_readings _ _).mpr
    constructor
    · simp only [trace, rebuild, tr, sub_add_cancel]
    change det T = (J-1-N-r)*r-k*(((J-1-N-r)*r-N)/k)
    rw [Int.mul_ediv_cancel' e, ← dt]
    ring
  have v := tag_sufficient b g rds
  exact ⟨e, v, conjugate_allowed v t⟩

def returned (m H N J : ℤ) (answer : ℤ → ℤ → Prop) (S : Op) :=
  ∃ k r, lastRow m H answer k r ∧ S = rebuild N J k r

theorem finite_recovery (p : 0 < m) (b : T.b ≠ 0) (h : |T.b| ≤ H) (t : permitted m T)
    {N J : ℤ} (n : N = readings T 0 1) (j : J = readings T 1 1)
    (data : ∀ r k, asked m H k r → (answer r k ↔ shifted m T r k)) :
    (∃! S, returned m H N J answer S) ∧
     ∀ S, returned m H N J answer S → conjugate m T S ∧ permitted m S := by
  have e := top_answer p b h data
  constructor
  · refine ⟨rebuild N J |T.b| (T.d % (m*|T.b|)),
      ⟨_, _, (e _ _).mpr ⟨rfl,rfl⟩,rfl⟩, ?_⟩
    rintro S ⟨k,r,a,rfl⟩
    obtain ⟨rfl,rfl⟩ := (e k r).mp a
    rfl
  rintro S ⟨k,r,a,rfl⟩
  obtain ⟨x,y⟩ := (e k r).mp a
  exact (normalized b t n j x y).2

end SplitArithmetic
