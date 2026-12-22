module

public import BeyondFixedMarks.Comparison

@[expose] public section

/-! A gap test requires fresh sites within a row only. -/

noncomputable section
namespace BeyondFixedMarks
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem RankComparison
open Filter Topology

def response (r : ℝ) (n m : ℕ) := 1 - (1 - r^n)^m

theorem response_bounds {r : ℝ} (hr : 0 ≤ r) (lt : r ≤ 1) (n m : ℕ) :
    1 - Real.exp (-(m*r^n)) ≤ response r n m ∧ response r n m ≤ m*r^n := by
  have b := pow_le_one₀ hr lt (n := n)
  have u := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(r^n)) m
  rw [← sub_eq_add_neg] at u
  refine ⟨sub_le_sub_left ?_ _,by unfold response; linarith⟩
  rw [← mul_neg,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr b) (by linarith [Real.add_one_le_exp (-(r^n))]) _

theorem response_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (lt : s ≤ 1) (n m : ℕ) :
    response r n m ≤ response s n m :=
  sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (hr.trans h) lt))
    (sub_le_sub_left (pow_le_pow_left₀ hr h n) _) m) _

def tolerance (k : ℕ) : ℝ := (1/2)^k / 4

theorem tolerances : HasSum tolerance (1/2) := by
  unfold tolerance
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).div_const 4 using 1
  norm_num

theorem select_rows {l h c : ℝ} (z : 0 ≤ l) (a : l < c) (b : c < h) (u : h ≤ 1) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ ∀ k,
      0 < w k ∧ response l (w k) (budget c (w k)) ≤ tolerance k ∧
      1 - tolerance k ≤ response h (w k) (budget c (w k)) := by
  have hc := z.trans_lt a
  have t := b.le.trans u
  have lo : Tendsto (fun n : ℕ => 2 * (l/c)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg z hc.le)
      ((div_lt_one hc).mpr a)).const_mul 2
  have hi : Tendsto (fun n : ℕ => Real.exp (-((h/c)^n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc).mpr b)))
  have ev (k : ℕ) : ∀ᶠ n : ℕ in atTop,
      response l n (budget c n) ≤ tolerance k ∧ 1 - tolerance k ≤ response h n (budget c n) := by
    have pos : 0 < tolerance k := by unfold tolerance; positivity
    filter_upwards [lo.eventually_lt_const pos,hi.eventually_lt_const pos] with n e d
    refine ⟨(response_bounds z (a.le.trans t) _ _).2.trans
      ((scaled_load hc t z n).2.trans e.le),le_trans ?_ (response_bounds (hc.le.trans b.le) u _ _).1⟩
    exact sub_le_sub_left ((Real.exp_le_exp.mpr
      (neg_le_neg (scaled_load hc t (hc.le.trans b.le) n).1)).trans d.le) _
  choose N hn using fun k => eventually_atTop.mp (ev k)
  let w : ℕ → ℕ := Nat.rec (N 0 + 1) (fun k x => max (N (k+1)) (x+1))
  have bound (k : ℕ) : N k ≤ w k ∧ 0 < w k := by
    cases k with
    | zero => exact ⟨Nat.le_succ _,Nat.succ_pos _⟩
    | succ k => exact ⟨le_max_left _ _,(Nat.succ_pos _).trans_le (le_max_right _ _)⟩
  exact ⟨w,strictMono_nat_of_lt_succ (fun k => Nat.lt_of_succ_le (le_max_right _ _)),
    fun k => ⟨(bound k).2,hn k _ (bound k).1⟩⟩

structure Interval where
  lo : ℚ
  hi : ℚ
  bot : 0 ≤ (lo : ℝ)
  gap : (lo : ℝ) < hi
  top : (hi : ℝ) ≤ 1

structure Rows (w : Interval) where
  n : ℕ → ℕ
  m : ℕ → ℕ
  low : ∀ k, response w.lo (n k) (m k) ≤ tolerance k
  high : ∀ k, 1 - tolerance k ≤ response w.hi (n k) (m k)

def selection (w : Interval) : Rows w := by
  let c : ℝ := ((w.lo : ℝ) + w.hi) / 2
  have u := select_rows w.bot (show (w.lo : ℝ) < c by unfold c; linarith [w.gap])
    (show c < w.hi by unfold c; linarith [w.gap]) w.top
  exact ⟨u.choose,fun k => budget c (u.choose k),
    fun k => (u.choose_spec.2 k).2.1,fun k => (u.choose_spec.2 k).2.2⟩

def trial {w : Interval} (s : Rows w) (x : Unary) (k : ℕ) : Unary :=
  appendBlocks (.bot Unit) (block x (s.n k)) (s.m k)

variable {A B : ArithmeticGaussianGeometry} {w : Interval} {x : Unary}

theorem upper_window (s : Rows w) (h : (w.hi : ℝ) ≤ num A x) : Covers A (trial s x) := by
  apply eq_of_le_of_rank_ge (M := A.M) le_top
  rw [show rank (⊤ : A.M.Sub Unit) = 1 from A.mass]
  have t : Tendsto (fun k => 1 - tolerance k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tolerances.summable.tendsto_atTop_zero
  refine le_of_tendsto t (.of_forall fun k => le_trans ?_
    (strict_mono_rank.monotone (le_iSup (fun j => ev A (trial s x j)) k)))
  change _ ≤ num A (trial s x k)
  rw [trial,row_rank]
  exact (s.high k).trans (response_mono (w.bot.trans w.gap.le) h (box A x).2 _ _)

theorem lower_window (s : Rows w) (h : num A x ≤ w.lo) :
    rank (M := A.M) (⨆ k, ev A (trial s x k)) ≤ 1/2 := by
  by_contra! g
  have z (k : ℕ) : num A (trial s x k) ≤ tolerance k := by
    rw [trial,row_rank]
    exact (response_mono (box A x).1 h (w.gap.le.trans w.top) _ _).trans (s.low k)
  obtain ⟨t,a⟩ := CompleteRankLattice.sup_strict_bound (L := A.M.Sub Unit)
    (fun n => ev A (trial s x n)) (sub_pos.mpr g)
  rw [sub_card_eq,sub_card_eq] at a
  have r := (finite_bound A _ t).trans ((Finset.sum_le_sum (s := t) (fun n _ => z n)).trans
    ((tolerances.summable.sum_le_tsum t (fun _ _ => by unfold tolerance; positivity)).trans
      tolerances.tsum_eq.le))
  linarith

theorem window_threshold (rows : ∀ u : Interval, Rows u) (A : ArithmeticGaussianGeometry)
    (x : Unary) (c : ℚ) (hc : (c : ℝ) ≤ 1) :
    (c : ℝ) ≤ num A x ↔ ∀ w : Interval, w.hi = c → Covers A (trial (rows w) x) := by
  constructor
  · intro h w e
    exact upper_window _ (by rw [e]; exact h)
  · intro h
    by_contra! lt
    obtain ⟨r,l,g⟩ := exists_rat_btwn lt
    let w : Interval := ⟨r,c,(box A x).1.trans l.le,g,hc⟩
    have b := lower_window (rows w) (A := A) (x := x) l.le
    rw [show (⨆ k, ev A (trial (rows w) x k)) = ⊤ from h w rfl,
      show rank (⊤ : A.M.Sub Unit) = 1 from A.mass] at b
    norm_num at b

def Windows (rows : ∀ w : Interval, Rows w) (A : ArithmeticGaussianGeometry)
    (p : Nat.Primes) (B : ArithmeticGaussianGeometry) (q : Nat.Primes) :=
  ∀ (y : Written Unit) (w : Interval),
    Sees A p (trial (rows w) (relabel Located.erase y)) →
    Sees B q (trial (rows w) (relabel Located.erase y))

theorem window_iff (rows : ∀ w : Interval, Rows w) (p q : Nat.Primes) :
    Windows rows A p B q ↔ ∀ u, Shadow A p u → Shadow B q u := by
  simp only [Windows,syntax_bridge,shadow]
  constructor
  · intro h
    apply refine_of_unary
    intro x
    by_contra! lt
    obtain ⟨c,l,g⟩ := exists_rat_btwn lt
    have b := g.le.trans (box A x).2
    apply l.not_ge
    refine (window_threshold rows _ x c b).mpr fun w e => ?_
    have t := h (relabel locate x) w
    rw [round_trip] at t
    exact t ((window_threshold rows _ x c b).mp g.le w e)
  · exact fun h y w => h _

end BeyondFixedMarks
