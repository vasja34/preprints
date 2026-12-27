module

public import CacheBarriers.LinearBarrier

@[expose] public section

/-!
# Nonlinear Sliding Counter and Close-Square Corridor

Formalizes Theorem 2(a):
- Exact `O(1)`-state sliding counter `badCount n x k` obeying
  `badCount n (x + 1) k + badFlag n (x + 1) = badCount n x k + badFlag n (x + k + 1)`
  and `unitFlag n x k = if badCount n x k = 0 then 1 else 0`, bypassing the
  offline separable linear cache barrier of `LinearBarrier` on sequential shifts.
- Close-square corridor `fast n b` on `b * (b + 1)` cells, soundness `corridor`,
  hybrid complete factorizer `hybrid_ok`, exact gap bounds (`near_floor`,
  `bound_gap`, `strip`, `diameter`), and gap-certificate verifier `certify_row`.
-/

namespace CacheBarriers

/-- Non-coprimality indicator `b_n(z) = 1[gcd(n, z) > 1]`. -/
def badFlag (n x : ℕ) : ℕ := if n.gcd x = 1 then 0 else 1

/-- Sliding window bad-element counter `C_n(x, k) = ∑_{1 ≤ i ≤ k} b_n(x + i)`. -/
def badCount (n x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => badCount n x k + badFlag n (x + k + 1)

/-- Exact `O(1)`-state unit-shift recurrence for the sliding counter. -/
theorem slide_step (n x k : ℕ) :
    badCount n (x + 1) k + badFlag n (x + 1) = badCount n x k + badFlag n (x + k + 1) := by
  induction k with
  | zero => simp [badCount]
  | succ k ih =>
    simp only [badCount, show x + 1 + k + 1 = x + (k + 1) + 1 by omega]
    omega

/-- Zero counter value characterizes coprimality of every integer in `(x, x + k]`. -/
theorem units_iff_zero (n x k : ℕ) :
    badCount n x k = 0 ↔ ∀ i, 0 < i → i ≤ k → n.gcd (x + i) = 1 := by
  induction k with
  | zero => simp [badCount]
  | succ k ih =>
    rw [badCount, Nat.add_eq_zero_iff, ih, Nat.add_assoc]
    simp only [badFlag, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
    constructor
    · rintro ⟨h, t⟩ i u v
      rcases eq_or_lt_of_le v with e | e
      · subst i; exact t
      · exact h i u (by omega)
    · exact fun h => ⟨fun i u v => h i u (by omega), h (k + 1) (by omega) (by omega)⟩

theorem coprime_window_iff_forall (n x k : ℕ) :
    n.gcd (windowProd x k) = 1 ↔ ∀ i, 0 < i → i ≤ k → n.gcd (x + i) = 1 := by
  induction k generalizing x with
  | zero => simp [windowProd]
  | succ k ih =>
    have hprod : windowProd x (k + 1) = (x + 1) * windowProd (x + 1) k := by
      unfold windowProd
      rw [List.range'_succ, List.prod_cons]
    change n.Coprime (windowProd x (k + 1)) ↔ _
    rw [hprod, Nat.coprime_mul_iff_right]
    have ih' : n.Coprime (windowProd (x + 1) k) ↔
        ∀ i, 0 < i → i ≤ k → n.gcd (x + 1 + i) = 1 := ih (x + 1)
    rw [ih']
    constructor
    · rintro ⟨h1, hrest⟩ i hi hle
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => exact h1
        | succ i =>
          have := hrest (i + 1) (by omega) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · intro hall
      refine ⟨hall 1 (by omega) (by omega), fun i hi hle => ?_⟩
      have := hall (i + 1) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- Direct bridge: the nonlinear readout `[badCount n x k = 0]` equals `unitFlag n x k`. -/
theorem counter_computes_unit_flag (n x k : ℕ) :
    unitFlag n x k = if badCount n x k = 0 then 1 else 0 := by
  unfold unitFlag
  by_cases h : badCount n x k = 0
  · have hc : n.gcd (windowProd x k) = 1 :=
      (coprime_window_iff_forall n x k).mpr ((units_iff_zero n x k).mp h)
    simp [h, hc]
  · have hc : n.gcd (windowProd x k) ≠ 1 :=
      fun hc => h ((units_iff_zero n x k).mpr ((coprime_window_iff_forall n x k).mp hc))
    simp [h, hc]

/-! ### Close-square corridor and gap bounds -/

def corrRoot (n a : ℕ) : ℕ := (4 * a * n).sqrt

def trialCell (n a j : ℕ) : ℕ :=
  let t := corrRoot n a + j
  let d := (t * t - 4 * a * n).sqrt
  if d * d + 4 * a * n = t * t then n.gcd (t + d) else 1

def corrGrid (n b : ℕ) : List ℕ :=
  (List.range' 1 b).flatMap fun a => (List.range (b + 1)).map (trialCell n a)

def selectDivisor (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | g :: l => if 1 < g ∧ g < n ∧ g ∣ n then g else selectDivisor n l

def fastCorridor (n b : ℕ) : ℕ := selectDivisor n (corrGrid n b)

theorem select_honest (n : ℕ) (l : List ℕ) :
    selectDivisor n l = 1 ∨
      (1 < selectDivisor n l ∧ selectDivisor n l < n ∧ selectDivisor n l ∣ n) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons g l ih =>
    rw [selectDivisor]
    split
    · exact Or.inr (by assumption)
    · exact ih

theorem select_picks (n g : ℕ) (l : List ℕ) (h : g ∈ l) (s : 1 < g ∧ g < n ∧ g ∣ n) :
    1 < selectDivisor n l ∧ selectDivisor n l < n ∧ selectDivisor n l ∣ n := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [selectDivisor]
    split
    · assumption
    · rename_i e
      rcases List.mem_cons.mp h with eq | mem
      · subst a; exact False.elim (e s)
      exact ih mem

theorem grid_size (n b : ℕ) : (corrGrid n b).length = b * (b + 1) := by
  have aux (l : List ℕ) :
      (l.flatMap fun a => (List.range (b + 1)).map (trialCell n a)).length =
        l.length * (b + 1) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  unfold corrGrid
  rw [aux, List.length_range']

theorem corridor_found (n a j b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hj : j ≤ b)
    (h : 1 < trialCell n a j ∧ trialCell n a j < n ∧ trialCell n a j ∣ n) :
    1 < fastCorridor n b ∧ fastCorridor n b < n ∧ fastCorridor n b ∣ n := by
  apply select_picks n _ _ _ h
  exact List.mem_flatMap.mpr ⟨a, List.mem_range'.mpr ⟨a - 1, by omega, by rw [one_mul]; omega⟩,
    List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩⟩

theorem square_hit (n a t d : ℕ) (h : d * d + 4 * a * n = t * t) :
    corrRoot n a ≤ t ∧ trialCell n a (t - corrRoot n a) = n.gcd (t + d) := by
  have ht : corrRoot n a ≤ t := by
    have e : 4 * a * n ≤ t * t := by omega
    simpa [Nat.sqrt_eq, corrRoot] using Nat.sqrt_le_sqrt e
  have hd : t * t - 4 * a * n = d * d := by omega
  refine ⟨ht, ?_⟩
  unfold trialCell
  rw [Nat.add_sub_of_le ht]
  simp only [hd, Nat.sqrt_eq, h, ↓reduceIte]

theorem corridor_geo (n a x y b : ℕ) (eq : x * y = a * n) (ha : 0 < a)
    (hab : a ≤ b) (bound : x + y ≤ corrRoot n a + b)
    (good : 1 < n.gcd (2 * max x y) ∧ n.gcd (2 * max x y) < n) :
    1 < fastCorridor n b ∧ fastCorridor n b < n ∧ fastCorridor n b ∣ n := by
  let d := max x y - min x y
  have sq : d * d + 4 * a * n = (x + y) * (x + y) := by
    rw [Nat.mul_assoc 4 a n, ← eq]
    unfold d
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h]
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]; ring
    · rw [max_eq_left h, min_eq_right h]
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]; ring
  have add : x + y + d = 2 * max x y := by unfold d; omega
  have e := (square_hit _ _ _ _ sq).2
  rw [add] at e
  apply corridor_found n a (x + y - corrRoot n a) b ha hab (by omega)
  rw [e]
  exact ⟨good.1, good.2, Nat.gcd_dvd_left ..⟩

theorem pair_bound (p q u : ℕ) (hp : 2 ≤ p) (hu : 0 < u) (h : 2 * u < q) :
    1 < (p * q).gcd (2 * (u * p)) ∧ (p * q).gcd (2 * (u * p)) < p * q := by
  have h1 : p ∣ (p * q).gcd (2 * (u * p)) :=
    Nat.dvd_gcd (Nat.dvd_mul_right ..) (dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _)
  have h2 : 0 < 2 * (u * p) := by positivity
  have h3 : 2 * (u * p) < p * q := by
    rw [← mul_assoc, mul_comm (2 * u)]
    exact Nat.mul_lt_mul_of_pos_left h (by omega)
  have h4 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (p * q) h2) h1
  have h5 := Nat.le_of_dvd h2 (Nat.gcd_dvd_right (p * q) _)
  omega

/-- Sufficient polynomial-corridor condition on `b * (b + 1)` cells. -/
theorem corridor (p q u v b : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hu : 0 < u) (hv : 0 < v) (h1 : 2 * u < q) (h2 : 2 * v < p)
    (small : u * v ≤ b) (close : u * p + v * q ≤ corrRoot (p * q) (u * v) + b) :
    1 < fastCorridor (p * q) b ∧ fastCorridor (p * q) b < p * q ∧
      fastCorridor (p * q) b ∣ p * q ∧ (corrGrid (p * q) b).length = b * (b + 1) := by
  have g : 1 < (p * q).gcd (2 * max (u * p) (v * q)) ∧
      (p * q).gcd (2 * max (u * p) (v * q)) < p * q := by
    rcases le_total (v * q) (u * p) with h | h
    · rw [max_eq_left h]; exact pair_bound p q u hp hu h1
    · rw [max_eq_right h, mul_comm p q]; exact pair_bound q p v hq hv h2
  obtain ⟨x, y, z⟩ := corridor_geo (p * q) (u * v) _ _ b (by ring) (by positivity) small close g
  exact ⟨x, y, z, grid_size ..⟩

def hybrid (n b : ℕ) : List ℕ :=
  let d := fastCorridor n b
  if d = 1 then solve n else solve d ++ solve (n / d)

theorem hybrid_ok (n b : ℕ) (hn : 0 < n) :
    (hybrid n b).prod = n ∧ ∀ p ∈ hybrid n b, Nat.Prime p := by
  have r : fastCorridor n b = 1 ∨
      (1 < fastCorridor n b ∧ fastCorridor n b < n ∧ fastCorridor n b ∣ n) :=
    select_honest _ _
  unfold hybrid
  dsimp only
  split
  · exact complete_all _ hn
  · rename_i e
    obtain ⟨l, h, d⟩ := r.resolve_left e
    obtain ⟨pe, pa⟩ := complete_all (fastCorridor n b) (by omega)
    obtain ⟨qe, qa⟩ := complete_all (n / fastCorridor n b) (Nat.div_pos h.le (by omega))
    rw [List.prod_append, pe, qe, Nat.mul_div_cancel' d]
    refine ⟨rfl, fun p mem => ?_⟩
    exact (List.mem_append.mp mem).elim (pa p) (qa p)

theorem semisplit (p q d : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : 1 < d) (e : d < p * q) (z : d ∣ p * q) : d = p ∨ d = q := by
  by_cases hd : p ∣ d
  · obtain ⟨k, rfl⟩ := hd
    rcases hq.eq_one_or_self_of_dvd k (Nat.dvd_of_mul_dvd_mul_left hp.pos z) with y | y
    · simp [y]
    · rw [y] at e; omega
  · have co := (hp.coprime_iff_not_dvd.mpr hd).symm
    rcases hq.eq_one_or_self_of_dvd d (co.dvd_of_dvd_mul_left z) with y | y
    · omega
    · exact Or.inr y

theorem two_primes (p q u v b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hu : 0 < u) (hv : 0 < v) (h1 : 2 * u < q) (h2 : 2 * v < p)
    (small : u * v ≤ b) (close : u * p + v * q ≤ corrRoot (p * q) (u * v) + b) :
    let g := fastCorridor (p * q) b
    (g = p ∧ p * q / g = q) ∨ (g = q ∧ p * q / g = p) := by
  obtain ⟨l, h, d, _⟩ := corridor p q u v b hp.two_le hq.two_le hu hv h1 h2 small close
  dsimp only
  rcases semisplit p q _ hp hq l h d with s | s
  · exact Or.inl ⟨s, by rw [s, Nat.mul_div_cancel_left _ hp.pos]⟩
  · exact Or.inr ⟨s, by rw [s, Nat.mul_div_cancel _ hq.pos]⟩

def residual (n a t : ℕ) : ℤ := (t : ℤ) ^ 2 - 4 * a * n

theorem residual_jump (n a t r : ℕ) :
    residual n a (t + r) = residual n a t + (r : ℤ) * (2 * t + r) := by
  unfold residual; push_cast; ring

theorem residual_jump_pair (n a t r : ℕ) :
    residual n a (t + (r + r)) = residual n a t + 2 * (r : ℤ) * (2 * t + 2 * r) := by
  rw [residual_jump]; push_cast; ring

theorem bill_grid (n b A d : ℕ) (hb : 1 ≤ b) :
    (corrGrid n b).length * (A * b ^ d) ≤ 2 * A * b ^ (d + 2) := by
  rw [grid_size]
  calc
    _ ≤ b * (2 * b) * (A * b ^ d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * A * b ^ (d + 2) := by rw [pow_add]; ring

/-! ### Quantitative gap bounds and non-square row certificates -/

theorem near_floor (n a j d : ℕ) (sq : d * d + 4 * a * n = (corrRoot n a + j) * (corrRoot n a + j)) :
    d * d ≤ (2 * corrRoot n a + j) * j := by
  have r : corrRoot n a * corrRoot n a ≤ 4 * a * n := Nat.sqrt_le _
  rw [show (corrRoot n a + j) * (corrRoot n a + j) =
    corrRoot n a * corrRoot n a + (2 * corrRoot n a + j) * j by ring] at sq
  omega

theorem bound_gap (n a H j d : ℕ) (h : corrRoot n a ≤ 4 * H) (l : j ≤ H)
    (sq : d * d + 4 * a * n = (corrRoot n a + j) * (corrRoot n a + j)) :
    d * d ≤ 9 * H * j :=
  (near_floor n a j d sq).trans (Nat.mul_le_mul_right j (by omega))

theorem strip (p q u v j d : ℕ) (eq : u * p + v * q = corrRoot (p * q) (u * v) + j)
    (sq : d * d + 4 * (u * v) * (p * q) =
      (corrRoot (p * q) (u * v) + j) * (corrRoot (p * q) (u * v) + j)) :
    u * p ≤ v * q + d ∧ v * q ≤ u * p + d := by
  rw [← eq] at sq
  have t : u * p * (u * p) + v * q * (v * q) = d * d + 2 * (u * p) * (v * q) := by
    nlinarith only [sq]
  generalize u * p = x, v * q = y at t ⊢
  constructor
  · by_contra! h
    have z : d < x - y := by omega
    have pos := Nat.mul_self_lt_mul_self z
    have e : (x - y) + y = x := Nat.sub_add_cancel (by omega)
    nlinarith only [e, t, pos]
  · by_contra! h
    have z : d < y - x := by omega
    have pos := Nat.mul_self_lt_mul_self z
    have e : (y - x) + x = y := Nat.sub_add_cancel (by omega)
    nlinarith only [e, t, pos]

theorem diameter (p u v r s D : ℕ)
    (hr : u * p ≤ v * r + D) (hs : v * s ≤ u * p + D) :
    v * (s - r) ≤ 2 * D := by
  rw [Nat.mul_sub]; omega

/-- Witness bracket certifying that `t^2 - z` is not a square without kernel `Nat.sqrt`. -/
def gapBracket (z t w : ℕ) : Prop :=
  t * t < z ∨ (w * w + z < t * t ∧ t * t < (w + 1) * (w + 1) + z)

instance (z t w : ℕ) : Decidable (gapBracket z t w) := by
  unfold gapBracket; infer_instance

theorem refuse_cell (n a j h w : ℕ) (r : corrRoot n a = h)
    (g : gapBracket (4 * a * n) (h + j) w) :
    trialCell n a j = 1 := by
  unfold trialCell; rw [r]; dsimp only
  split
  · rename_i e
    let y := ((h + j) * (h + j) - 4 * a * n).sqrt
    change y * y + 4 * a * n = (h + j) * (h + j) at e
    rcases g with g | ⟨l, u⟩
    · omega
    rcases lt_or_ge w y with hlt | hge
    · have : (w + 1) * (w + 1) ≤ y * y := Nat.mul_le_mul hlt hlt; omega
    · have := Nat.mul_le_mul hge hge; omega
  · rfl

def verifyRow (z t : ℕ) : List ℕ → Bool
  | [] => true
  | w :: l => decide (gapBracket z t w) && verifyRow z (t + 1) l

theorem valid_row (n a h j : ℕ) (l : List ℕ)
    (r : corrRoot n a = h) (e : verifyRow (4 * a * n) (h + j) l = true) :
    ∀ i, i < l.length → trialCell n a (j + i) = 1 := by
  induction l generalizing j with
  | nil => simp
  | cons w l ih =>
    simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq] at e
    intro i hi
    cases i with
    | zero => exact refuse_cell n a j h w r e.1
    | succ i =>
      rw [show j + i.succ = j + 1 + i by omega]
      exact ih (j + 1) (by rw [← Nat.add_assoc]; exact e.2) i (Nat.lt_of_succ_lt_succ hi)

def rowOkay (n a h : ℕ) (ws : List ℕ) (b : ℕ) : Bool :=
  decide (h * h ≤ 4 * a * n ∧ 4 * a * n < (h + 1) * (h + 1)) &&
    decide (ws.length = b + 1) && verifyRow (4 * a * n) h ws

theorem certify_row (n a h : ℕ) (ws : List ℕ) (b : ℕ) (ok : rowOkay n a h ws b = true) :
    ∀ j, j ≤ b → trialCell n a j = 1 := by
  simp only [rowOkay, Bool.and_eq_true, decide_eq_true_eq] at ok
  have r : corrRoot n a = h := by
    unfold corrRoot
    have u := Nat.le_sqrt.mpr ok.1.1.1
    have v := Nat.sqrt_lt.mpr ok.1.1.2
    omega
  intro j hj
  simpa using valid_row n a h 0 ws r ok.2 j (by rw [ok.1.2]; omega)

theorem blank_corridor (n b : ℕ) (h : ∀ a, 1 ≤ a → a ≤ b → ∀ j, j ≤ b → trialCell n a j = 1) :
    fastCorridor n b = 1 := by
  have aux (l : List ℕ) (H : ∀ g ∈ l, g = 1) : selectDivisor n l = 1 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      have u := H x (by simp)
      have hnot : ¬ (1 < 1 ∧ 1 < n ∧ 1 ∣ n) := by omega
      simp only [selectDivisor, u, hnot, ↓reduceIte]
      exact ih (fun z hz => H z (by simp [hz]))
  apply aux
  intro g hmem
  obtain ⟨a, ha, ha'⟩ := List.mem_flatMap.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha'
  apply h
  · omega
  · omega
  · have := List.mem_range.mp hj; omega

end CacheBarriers
