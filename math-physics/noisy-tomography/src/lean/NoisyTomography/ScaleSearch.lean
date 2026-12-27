import NoisyTomography.Separation

/-! Calibration without an energy cap. Readings at different scales may be inconsistent. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {r f x e ε a b q : ℝ}

theorem tail_mono (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) : tailRank a ≤ tailRank b := by
  rw [tailRank,tailRank,ite_eq_left ha,ite_eq_left hb]
  exact sub_le_sub_left (Phi_strict.monotone
    (inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt h))) _

theorem tail_inverse (hx : 0 < x) : tailRank (x⁻¹^2) = 1-Phi x := by
  rw [tailRank,ite_eq_left (by positivity : 0 < x⁻¹^2), Real.sqrt_sq (by positivity),inv_inv]

theorem choose_inner (hf : 1 < f) (h : 2*ε < contrast f) :
    ∃ r x, 1 < r ∧ r < f ∧ 0 < x ∧ 2*ε < shift r x := by
  have c : Continuous (fun r => shift r (peak f)) :=
    (Phi_continuous.comp (continuous_id.mul continuous_const)).sub continuous_const
  have ev := (c.tendsto f).eventually_const_lt h
  obtain ⟨r,hr,hr',a⟩ := ((eventually_gt_nhds hf).and ev).exists_lt
  exact ⟨r,peak f,hr',hr,peak_pos hf,a⟩

def pitch (f r : ℝ) := f^2/r^2

def energyAt (r x a e : ℝ) := ((r*x)⁻¹^2/a)*e
def scaleAt (r x a : ℝ) := (r*x)⁻¹/√a

theorem energy_scale (ha : 0 < a) : scaleAt r x a ^ 2 * e = energyAt r x a e := by
  rw [scaleAt,energyAt,div_pow,Real.sq_sqrt ha.le]

def GoodRank (ε r x a e answer : ℝ) :=
  |answer-tailRank (energyAt r x a e)| ≤ ε

def high (ε r x answer : ℝ) := 1-Phi (r*x)+ε < answer

theorem two_decisions (hr : 1 < r) (hx : 0 < x) (h : 2*ε < shift r x)
    (ha : 0 < a) (he : 0 < e) {answer : ℝ} (ok : GoodRank ε r x a e answer) :
    (high ε r x answer → a < e) ∧ (¬high ε r x answer → e < r^2*a) := by
  have hr0 : 0 < r := by linarith
  have p : 0 < energyAt r x a e := by unfold energyAt; positivity
  have u := abs_le.mp ok
  unfold high
  unfold shift at h
  constructor
  · intro hh
    by_contra! hc
    have b : energyAt r x a e ≤ (r*x)⁻¹^2 := by
      unfold energyAt
      simpa [ha.ne'] using mul_le_mul_of_nonneg_left hc
        (show 0 ≤ (r*x)⁻¹^2/a by positivity)
    have t := tail_mono p (sq_pos_of_pos (inv_pos.mpr (mul_pos hr0 hx))) b
    rw [tail_inverse (mul_pos hr0 hx)] at t
    linarith only [u.2,hh,t]
  · intro hh
    by_contra! hc
    have b : x⁻¹^2 ≤ energyAt r x a e := by
      unfold energyAt
      have eq : x⁻¹^2 = (r*x)⁻¹^2/a*(r^2*a) := by field_simp
      exact eq.le.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    have t := tail_mono (by positivity) p b
    rw [tail_inverse hx] at t
    linarith only [u.1,le_of_not_gt hh,t,h]

def Band (ε f r x e : ℝ) (answers : ℤ → ℝ) :=
  ∀ k : ℤ, GoodRank ε r x (pitch f r ^ k) e (answers k)

def Crossing (ε r x : ℝ) (answers : ℤ → ℝ) (k : ℤ) :=
  high ε r x (answers k) ∧ ¬ high ε r x (answers (k+1))

theorem pitch_gt (hr : 1 < r) (hf : r < f) : 1 < pitch f r := by
  rw [pitch,one_lt_div (by nlinarith : 0 < r^2)]
  nlinarith

theorem scales_end (hq : 1 < q) (he : 0 < e) :
    ∃ N : ℕ, r^2*q^(-(N:ℤ)) ≤ e ∧ e ≤ q^(N:ℤ) := by
  have hp : 0 < q := by linarith
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (max (r^2/e) e) hq
  rw [max_lt_iff] at hN
  refine ⟨N,?_,by simpa using hN.2.le⟩
  rw [_root_.zpow_neg,_root_.zpow_natCast,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact ((div_lt_iff₀ he).mp hN.1).le

theorem finite_crossing {P : ℤ → Prop} (N : ℕ) (a : P (-N)) (b : ¬ P N) :
    ∃ k : ℤ, -(N:ℤ) ≤ k ∧ k < N ∧ P k ∧ ¬ P (k+1) := by
  obtain ⟨j,⟨hj,nj⟩,low⟩ := Int.exists_least_of_bdd
    (P := fun j => -(N:ℤ) ≤ j ∧ ¬ P j) ⟨-N,fun _ h => h.1⟩ ⟨N,by omega,b⟩
  have hn : j ≠ -(N:ℤ) := by rintro rfl; contradiction
  have hjn : j ≤ N := low N ⟨by omega,b⟩
  refine ⟨j-1,by omega,by omega,?_,by simpa using nj⟩
  by_contra h
  have := low (j-1) ⟨by omega,h⟩
  omega

theorem calibrate (hr : 1 < r) (hf : r < f) (hx : 0 < x) (h : 2*ε < shift r x)
    (he : 0 < e) {answers : ℤ → ℝ} (ok : Band ε f r x e answers)
    {k : ℤ} (hk : Crossing ε r x answers k) :
    let estimate := f * pitch f r ^ k
    e < f * estimate ∧ estimate < f * e := by
  have pq : 0 < pitch f r := lt_trans zero_lt_one (pitch_gt hr hf)
  have pf : 0 < f := by linarith
  have low := (two_decisions hr hx h (by positivity) he (ok k)).1 hk.1
  have up := (two_decisions hr hx h (by positivity) he (ok (k+1))).2 hk.2
  refine ⟨?_,mul_lt_mul_of_pos_left low pf⟩
  rw [zpow_add₀ pq.ne',zpow_one] at up
  have eq : r^2*(pitch f r ^ k * pitch f r) = f*(f*pitch f r ^ k) := by
    unfold pitch
    have : 0 < r := by linarith
    field_simp
  exact up.trans_eq eq

theorem search_stops (hr : 1 < r) (hf : r < f) (hx : 0 < x) (h : 2*ε < shift r x)
    (he : 0 < e) {answers : ℤ → ℝ} (ok : Band ε f r x e answers) {N : ℕ}
    (a : r^2 * pitch f r ^ (-(N:ℤ)) ≤ e) (b : e ≤ pitch f r ^ (N:ℤ)) :
    ∃ k : ℤ, -(N:ℤ) ≤ k ∧ k < N ∧ Crossing ε r x answers k := by
  have pq : 0 < pitch f r := lt_trans zero_lt_one (pitch_gt hr hf)
  have dec (k : ℤ) := two_decisions hr hx h (by positivity) he (ok k)
  exact finite_crossing (P := fun i => high ε r x (answers i)) N
    (by by_contra n; exact a.not_gt ((dec _).2 n)) (fun z => b.not_gt ((dec _).1 z))

end NoisyTomography
