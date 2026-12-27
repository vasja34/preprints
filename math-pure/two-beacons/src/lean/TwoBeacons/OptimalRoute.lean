module
public import TwoBeacons.FactorPaths

@[expose] public section
namespace TwoBeacons.Route

/-!
# Residual Optimization, Optimal Route Cost `M(N)`, and 1-Bit Toll Equivalence

Pure core-Lean formalization (built solely on `TwoBeacons.FactorPaths`) of
simultaneous optimality and uniqueness of nonincreasing-prime descent on the
divisibility lattice, the exact block identity `M(N)^2 = N^(μ+1) d^(μ-1) M(d)^2`,
the deterministic divisor-free decoder `unpack`, and the exact 1-bit toll
equivalence `Hit n τ ↔ n / p_max(n) ≤ τ`.
-/

/-- Label list of a saturated divisor route. -/
abbrev Word := List Nat

variable {n m p q d : Nat} {w z : Word}

/-- Nonincreasing order on prime labels. -/
def Down (w : Word) : Prop := w.Pairwise (fun x y => y ≤ x)

/-- Stepwise remainder dominance: `w` has no larger remainder than `z` at every position. -/
def Ahead (w z : Word) : Prop := ∀ i : Nat, prod (w.drop i) ≤ prod (z.drop i)

/-- Additive state work `∑ f(n_i)` along a divisor route. -/
def work (f : Nat → Nat) : Word → Nat
  | [] => 0
  | x :: u => f (prod (x :: u)) + work f u

/-- Multiplicative route cost `∏ n_i` along a divisor route. -/
def score : Word → Nat
  | [] => 1
  | x :: u => prod (x :: u) * score u

/-- Predicate certifying that `e` is the exact minimum multiplicative route cost `M(n)`. -/
def Optimal (n e : Nat) : Prop :=
  (∃ w, Route n 1 w ∧ score w = e) ∧ ∀ z, Route n 1 z → e ≤ score z

/-- All routes between `n` and `m` have equal length `Ω_pf(n / m)`. -/
theorem same_length (h : Route n m w) (h' : Route n m z) :
    w.length = z.length := (unique h h').length_eq

/-- The first covering step from a composite number yields a proper divisor. -/
theorem first_gives_divisor (h : Cover n d) (hc : ¬ Prime n) :
    1 < d ∧ d < n ∧ d ∣ n := by
  have a := h.1
  have b := (cover_iff.mp h).2.2
  have c : d ≠ 1 := by intro he; rw [he, Nat.div_one] at b; exact hc b
  exact ⟨by omega, h.2.1, h.2.2.1⟩

/-- Every tail of a prime-labeled word is prime-labeled. -/
theorem tail_labels (h : Labels (p :: w)) : Labels w :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Simplification of routes ending at `1`. -/
theorem route_to_one : Route n 1 w ↔ Labels w ∧ n = prod w := by
  simp [route_iff]

/-- Insert a natural number into a nonincreasing list. -/
def insertDesc (x : Nat) : Word → Word
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

/-- Sort a word in nonincreasing order by insertion sort. -/
def sortDesc : Word → Word
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- Insertion produces a permutation of `x :: w`. -/
theorem insert_desc_perm (x : Nat) (w : Word) : (insertDesc x w).Perm (x :: w) := by
  induction w with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

/-- Insertion preserves nonincreasing order. -/
theorem insert_desc_down (x : Nat) {w : Word} (hw : Down w) : Down (insertDesc x w) := by
  induction w with
  | nil => simp [insertDesc, Down]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hw
    unfold insertDesc
    split
    · rename_i hle
      refine List.pairwise_cons.mpr ⟨?_, hw⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hle
      · exact Nat.le_trans (hy z hmem) hle
    · rename_i hnot
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      have hmem := (insert_desc_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · exact hy z hmem'

/-- Sorting produces a permutation of the input word. -/
theorem sort_desc_perm (w : Word) : (sortDesc w).Perm w := by
  induction w with
  | nil => simp [sortDesc]
  | cons x xs ih =>
    exact (insert_desc_perm x (sortDesc xs)).trans (List.Perm.cons x ih)

/-- Sorting always produces a nonincreasing word. -/
theorem sort_desc_down (w : Word) : Down (sortDesc w) := by
  induction w with
  | nil => simp [sortDesc, Down]
  | cons x xs ih => exact insert_desc_down x ih

/-- Every positive integer admits a nonincreasing-prime route to `1`. -/
theorem down_exists (hn : 0 < n) : ∃ w, Route n 1 w ∧ Down w := by
  obtain ⟨w, hw, he⟩ := factor_exists hn
  refine ⟨sortDesc w, (paths_are_permutations (route_to_one.mpr ⟨hw, he⟩)).mpr
    (sort_desc_perm w).symm, sort_desc_down w⟩

/-- Removing the maximum prime first dominates removing any other prime first at every position. -/
theorem remove_max (hp : 0 < p) (mem : p ∈ z) (bound : ∀ x ∈ z, x ≤ p) :
    Ahead (z.erase p) z.tail := by
  induction z with
  | nil => simp at mem
  | cons q z ih =>
    by_cases e : q = p
    · subst q; simp [Ahead]
    · have m' := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      have hq := bound q List.mem_cons_self
      have hz := ih m' (fun x hx => bound x (List.mem_cons_of_mem _ hx))
      intro i
      cases i with
      | zero =>
        rw [List.drop_zero, List.drop_zero, List.tail_cons]
        apply Nat.le_of_mul_le_mul_left _ hp
        have h := prod_perm (List.perm_cons_erase mem)
        rw [prod, prod] at h
        rw [← h]
        exact Nat.mul_le_mul_right _ hq
      | succ i =>
        rw [List.erase_cons_tail (by simpa [beq_iff_eq] using e), List.drop_succ_cons,
            List.tail_cons, ← List.drop_tail]
        exact hz i

/-- A nonincreasing prime route dominates every permutation at every intermediate step. -/
theorem down_ahead (hw : Labels w) (hs : Down w) (h : w.Perm z) : Ahead w z := by
  induction w generalizing z with
  | nil => rw [← h.nil_eq]; simp [Ahead]
  | cons p w ih =>
    obtain ⟨a, b⟩ := List.pairwise_cons.mp hs
    have mem : p ∈ z := h.mem_iff.mp List.mem_cons_self
    have pe := (h.trans (List.perm_cons_erase mem)).cons_inv
    have rest := ih (tail_labels hw) b pe
    have hp := Nat.lt_trans Nat.zero_lt_one (hw p List.mem_cons_self).1
    have ma := remove_max hp mem (by
      intro x hx
      rcases List.mem_cons.mp (h.mem_iff.mpr hx) with he | he
      · exact Nat.le_of_eq he
      · exact a x he)
    intro i
    cases i with
    | zero => simpa using Nat.le_of_eq (prod_perm h)
    | succ i =>
      rw [List.drop_succ_cons, ← List.drop_tail]
      exact Nat.le_trans (rest i) (ma i)

/-- Stepwise dominance passes to tails. -/
theorem ahead_tail (h : Ahead (p :: w) (q :: z)) : Ahead w z := fun i => h (i + 1)

/-- Stepwise dominance minimizes every nondecreasing additive state work `work f`. -/
theorem work_min (f : Nat → Nat) (mon : ∀ a b, a ≤ b → f a ≤ f b)
    (hl : w.length = z.length) (hd : Ahead w z) : work f w ≤ work f z := by
  induction w generalizing z with
  | nil => simp [work]
  | cons p w ih =>
    cases z with
    | nil => simp at hl
    | cons q z =>
      exact Nat.add_le_add (mon _ _ (hd 0)) (ih (by simpa using hl) (ahead_tail hd))

/-- Stepwise dominance minimizes multiplicative route cost `score`. -/
theorem score_min (hl : w.length = z.length) (hd : Ahead w z) : score w ≤ score z := by
  induction w generalizing z with
  | nil => have he : z = [] := List.length_eq_zero_iff.mp hl.symm; simp [he]
  | cons p w ih =>
    cases z with
    | nil => simp at hl
    | cons q z =>
      exact Nat.mul_le_mul (hd 0) (ih (by simpa using hl) (ahead_tail hd))

/-- Simultaneous optimality: the nonincreasing prime route minimizes every intermediate state,
the multiplicative score `M(N)`, and every monotone additive cost `work f`. -/
theorem best_at_every_step (h : Route n 1 w) (hs : Down w) (g : Route n 1 z) :
    Ahead w z ∧ score w ≤ score z ∧
      ∀ f : Nat → Nat, (∀ a b, a ≤ b → f a ≤ f b) → work f w ≤ work f z := by
  have hd := down_ahead (route_to_one.mp h).1 hs (unique h g)
  have hl := same_length h g
  exact ⟨hd, score_min hl hd, fun f mon => work_min f mon hl hd⟩

/-- A nonincreasing prime route realizes `Optimal n (score w)`. -/
theorem realizes_min (h : Route n 1 w) (hs : Down w) : Optimal n (score w) :=
  ⟨⟨w, h, rfl⟩, fun _ hz => (best_at_every_step h hs hz).2.1⟩

/-- Existence of the optimal route cost `M(n)` for every `n > 0`. -/
theorem optimal_exists (hn : 0 < n) : ∃ e, Optimal n e := by
  obtain ⟨_, h, hs⟩ := down_exists hn
  exact ⟨_, realizes_min h hs⟩

/-- Uniqueness of the optimal value `M(n)`. -/
theorem optimal_unique {e f : Nat} (he : Optimal n e) (hf : Optimal n f) : e = f := by
  obtain ⟨w, hw, rfl⟩ := he.1
  obtain ⟨z, hz, rfl⟩ := hf.1
  exact Nat.le_antisymm (he.2 z hz) (hf.2 w hw)

/-- Positivity of `score w` on prime-labeled words. -/
theorem score_pos (hw : Labels w) : 0 < score w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons p w ih => exact Nat.mul_pos (prod_pos hw) (ih (tail_labels hw))

/-- Strict tie-breaking: equal multiplicative scores under stepwise dominance force identical routes. -/
theorem score_tie (hw : Labels w) (hz : Labels z)
    (hl : w.length = z.length) (hd : Ahead w z) (he : score w = score z) :
    w = z ∧ prod w = prod z := by
  induction w generalizing z with
  | nil =>
    have he' : z = [] := List.length_eq_zero_iff.mp hl.symm
    simp [he']
  | cons p w ih =>
    cases z with
    | nil => simp at hl
    | cons q z =>
      have len : w.length = z.length := by simpa using hl
      have tails := ahead_tail hd
      have sp := score_pos (tail_labels hz)
      have e1 : prod (p :: w) = prod (q :: z) := by
        apply Nat.le_antisymm (hd 0)
        exact Nat.le_of_not_lt fun lt =>
          Nat.ne_of_lt (Nat.mul_lt_mul_of_lt_of_le lt (score_min len tails) sp) he
      have e2 := he
      rw [score, score, ← e1] at e2
      obtain ⟨rfl, _⟩ := ih (tail_labels hw) (tail_labels hz) len tails
        (Nat.mul_left_cancel (prod_pos hw) e2)
      exact ⟨by rw [Nat.mul_right_cancel (prod_pos (tail_labels hw)) (show p * prod w = q * prod w from e1)], e1⟩

/-- Unique minimizer theorem: the nonincreasing prime route is the unique minimizer of `score`. -/
theorem unique_minimizer (h : Route n 1 w) (hs : Down w) (g : Route n 1 z)
    (eq : score w = score z) : w = z :=
  (score_tie (route_to_one.mp h).1 (route_to_one.mp g).1
    (same_length h g) (best_at_every_step h hs g).1 eq).1

/-- Prefix block repeating the largest prime `p` `k` times before tail `w`. -/
def prefixBlock (p k : Nat) (w : Word) : Word := List.replicate k p ++ w

/-- Step recurrence for `prefixBlock`. -/
theorem block_succ (p k : Nat) (w : Word) :
    prefixBlock p (k + 1) w = p :: prefixBlock p k w := by
  simp [prefixBlock, List.replicate_succ]

/-- Product identity for `prefixBlock`. -/
theorem block_prod (p k : Nat) (w : Word) :
    prod (prefixBlock p k w) = p ^ k * prod w := by
  induction k with
  | zero => simp [prefixBlock]
  | succ k ih => rw [block_succ, prod, ih, Nat.pow_succ', Nat.mul_assoc]

/-- Decomposition of any nonempty nonincreasing prime route into its maximal prime block and strictly smaller tail. -/
theorem strip (hs : Down (p :: z)) (hz : Labels (p :: z)) :
    ∃ k w, p :: z = prefixBlock p (k + 1) w ∧ Down w ∧ Labels w ∧ ∀ x ∈ w, x < p := by
  induction z with
  | nil => exact ⟨0, [], by simp [prefixBlock], by simp [Down], by simp [Labels], by simp⟩
  | cons q z ih =>
    obtain ⟨leq, t⟩ := List.pairwise_cons.mp hs
    by_cases eq : q = p
    · subst q
      obtain ⟨k, w, e, a, b, c⟩ := ih t (tail_labels hz)
      exact ⟨k + 1, w, by rw [block_succ, ← e], a, b, c⟩
    · have lt := Nat.lt_of_le_of_ne (leq q List.mem_cons_self) eq
      refine ⟨0, q :: z, by simp [prefixBlock], t, tail_labels hz, ?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with e | hm
      · exact e.symm ▸ lt
      · exact Nat.lt_of_le_of_lt ((List.pairwise_cons.mp t).1 x hm) lt

/-- Exact block identity `M(N)^2 = N^(μ + 1) * d^(μ - 1) * M(d)^2` for `μ = k + 1`. -/
theorem block_identity (p k : Nat) (w : Word) :
    score (prefixBlock p (k + 1) w) ^ 2 =
      prod (prefixBlock p (k + 1) w) ^ (k + 2) * (prod w ^ k * score w ^ 2) := by
  induction k with
  | zero => simp [prefixBlock, List.replicate_succ, score, Nat.mul_pow]
  | succ k ih =>
    rw [block_succ, score, prod, Nat.mul_pow, ih]
    let m := prod (prefixBlock p (k + 1) w)
    have e : m = p ^ (k + 1) * prod w := block_prod _ _ _
    change (p * m) ^ 2 * (m ^ (k + 2) * (prod w ^ k * score w ^ 2)) =
      (p * m) ^ (k + 1 + 2) * (prod w ^ (k + 1) * score w ^ 2)
    rw [Nat.pow_add (p * m) (k + 1) 2, Nat.mul_pow _ _ (k + 1), Nat.pow_succ m (k + 1),
        Nat.pow_succ (prod w) k]
    have t : m ^ (k + 1) * m = m ^ (k + 1) * (p ^ (k + 1) * prod w) :=
      congrArg (fun a => m ^ (k + 1) * a) e
    rw [t]
    ac_rfl

/-- An absent prime does not divide the tail product. -/
theorem missed_prod (hp : Prime p) (hw : Labels w) (hm : p ∉ w) :
    ¬ p ∣ prod w := fun h => hm (prime_hits hp hw h)

/-- An absent prime does not divide the tail score. -/
theorem missed_score (hp : Prime p) (hw : Labels w) (hm : p ∉ w) :
    ¬ p ∣ score w := by
  induction w with
  | nil => exact fun e => Nat.ne_of_lt hp.1 (Nat.eq_one_of_dvd_one e).symm
  | cons q w ih =>
    rw [score]
    intro h
    exact (prime_dvd_mul hp h).elim (missed_prod hp hw hm)
      (ih (tail_labels hw) (fun h => hm (List.mem_cons_of_mem _ h)))

/-- Non-divisibility of prime powers by an absent prime. -/
theorem missed_pow (hp : Prime p) (hm : ¬ p ∣ d) (k : Nat) : ¬ p ∣ d ^ k := by
  induction k with
  | zero => exact fun e => Nat.ne_of_lt hp.1 (Nat.eq_one_of_dvd_one e).symm
  | succ k ih =>
    rw [Nat.pow_succ]
    intro h
    exact (prime_dvd_mul hp h).elim ih hm

/-- Every prime dividing `p^k` equals `p`. -/
theorem prime_dvd_prime_pow (hq : Prime q) (hp : Prime p) (k : Nat) (h : q ∣ p ^ k) : q = p := by
  induction k with
  | zero => exact False.elim ((Nat.ne_of_lt hq.1) (Nat.eq_one_of_dvd_one h).symm)
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hq h with hk | h1
    · exact ih hk
    · rcases hp.2 q h1 with hq1 | hqp
      · exact False.elim ((Nat.ne_of_lt hq.1) hq1.symm)
      · exact hqp

/-- Coprimality with powers of a prime not dividing `d`. -/
theorem coprime_pow (hp : Prime p) (hm : ¬ p ∣ d) (k : Nat) : Nat.gcd d (p ^ k) = 1 := by
  have hgpos : 0 < Nat.gcd d (p ^ k) :=
    Nat.gcd_pos_of_pos_right d (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp.1))
  obtain ⟨u, hu, heq⟩ := factor_exists hgpos
  cases u with
  | nil => exact heq
  | cons q rest =>
    have hq : Prime q := hu q List.mem_cons_self
    have hqg : q ∣ Nat.gcd d (p ^ k) := by rw [heq, prod]; exact Nat.dvd_mul_right _ _
    have hqp : q = p := prime_dvd_prime_pow hq hp k (Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _))
    exact False.elim (hm (hqp ▸ Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _)))

/-- Every word product divides its score. -/
theorem prod_dvd_score (w : Word) : prod w ∣ score w := by
  cases w with
  | nil => exact Nat.dvd_refl _
  | cons q u => exact Nat.dvd_mul_right _ _

/-- Exact GCD isolation of the strictly smaller cofactor `d = prod w`. -/
theorem gcd_tail (k : Nat) (hp : Prime p) (hw : Labels w) (hm : p ∉ w) :
    Nat.gcd (p ^ (k + 1) * prod w) (prod w ^ k * score w ^ 2) = prod w := by
  let r := prod w ^ k * score w ^ 2
  have hr : ¬ p ∣ r := by
    intro h
    exact (prime_dvd_mul hp h).elim (missed_pow hp (missed_prod hp hw hm) _)
      (missed_pow hp (missed_score hp hw hm) _)
  have hwr : prod w ∣ r := by
    have h : prod w ∣ score w ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.dvd_trans (prod_dvd_score _) (Nat.dvd_mul_right _ _)
    exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)
  apply Nat.dvd_antisymm
  · have hg : ¬ p ∣ Nat.gcd (p ^ (k + 1) * prod w) r :=
      fun h => hr (Nat.dvd_trans h (Nat.gcd_dvd_right _ _))
    have hcop : Nat.Coprime (Nat.gcd (p ^ (k + 1) * prod w) r) (p ^ (k + 1)) :=
      coprime_pow hp hg (k + 1)
    exact hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_gcd (Nat.dvd_mul_left _ _) hwr

/-- Exact maximal power `n^j ∣ v` and `¬ n^(j + 1) ∣ v`. -/
def LastPower (n v j : Nat) : Prop := n ^ j ∣ v ∧ ¬ n ^ (j + 1) ∣ v

/-- Uniqueness of the maximal exponent `j`. -/
theorem last_unique {j k v : Nat} (a : LastPower n v j) (b : LastPower n v k) :
    j = k := by
  have h : ¬ j < k := fun lt => a.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ lt) b.1)
  have h' : ¬ k < j := fun lt => b.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ lt) a.1)
  omega

/-- Maximal power extraction from `v = n^j * r` with `¬ n ∣ r`. -/
theorem last_of_eq {r j v : Nat} (hn : 0 < n) (e : v = n ^ j * r) (h : ¬ n ∣ r) :
    LastPower n v j ∧ v / n ^ j = r := by
  refine ⟨⟨e.symm ▸ Nat.dvd_mul_right _ _, ?_⟩, Nat.div_eq_of_eq_mul_right (Nat.pow_pos hn) e⟩
  rw [e, Nat.pow_succ]
  exact fun hd => h (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hn) hd)

/-- Strict descent after removing a maximal prime-power block. -/
theorem drop_block (k : Nat) (hp : Prime p) (hw : Labels w) :
    prod w < p ^ (k + 1) * prod w := by
  have high : 1 < p ^ (k + 1) := Nat.lt_of_lt_of_le hp.1 (by
    have h := Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one hp.1)
      (show 1 ≤ k + 1 by omega)
    rwa [Nat.pow_one] at h)
  simpa using Nat.mul_lt_mul_of_pos_right high (prod_pos hw)

/-- Route length bound `2^|w| ≤ prod w`. -/
theorem length_bound (hw : Labels w) : 2 ^ w.length ≤ prod w := by
  induction w with
  | nil => simp [prod]
  | cons q w ih =>
    rw [List.length_cons, Nat.pow_succ', prod]
    exact Nat.mul_le_mul (hw q List.mem_cons_self).1 (ih (tail_labels hw))

/-- Score upper bound `score w ≤ (prod w)^|w|`. -/
theorem score_bound (hw : Labels w) : score w ≤ (prod w) ^ w.length := by
  induction w with
  | nil => simp [score]
  | cons q w ih =>
    have h : prod w ≤ prod (q :: w) := by
      simpa [prod] using Nat.mul_le_mul_right (prod w)
        (Nat.le_of_lt (hw q List.mem_cons_self).1)
    rw [List.length_cons, Nat.pow_succ', score]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (ih (tail_labels hw)) (Nat.pow_le_pow_left h _))

/-- Predicate certifying `v = M(n)^2`. -/
def OptimalSq (n v : Nat) : Prop := ∃ e, Optimal n e ∧ v = e ^ 2

/-- Bit-size bound: `0 < M(n)^2 ≤ n^(2 * log2 n)`. -/
theorem input_bound {v : Nat} (hn : 0 < n) (hv : OptimalSq n v) :
    0 < v ∧ v ≤ n ^ (2 * n.log2) := by
  obtain ⟨e, ⟨⟨w, hw, rfl⟩, _⟩, rfl⟩ := hv
  obtain ⟨hw', h⟩ := route_to_one.mp hw
  rw [h] at hn ⊢
  have l := (Nat.le_log2 (Nat.ne_of_gt hn)).mpr (length_bound hw')
  refine ⟨Nat.pow_pos (score_pos hw'), ?_⟩
  have h1 := Nat.pow_le_pow_left (score_bound hw') 2
  rw [← Nat.pow_mul, Nat.mul_comm] at h1
  exact Nat.le_trans h1 (Nat.pow_le_pow_right hn (Nat.mul_le_mul_left _ l))

/-- Executable descending scan for the largest exponent `j ≤ b` with `n^j ∣ v`. -/
def scan (n v : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if n ^ (i + 1) ∣ v then i + 1 else scan n v i

/-- Correctness of `scan` whenever `j ≤ b`. -/
theorem scan_correct {v j b : Nat} (h : LastPower n v j) (hb : j ≤ b) :
    scan n v b = j := by
  induction b with
  | zero => exact (Nat.eq_zero_of_le_zero hb).symm
  | succ b ih =>
    by_cases hj : j = b + 1
    · subst j; simp [scan, h.1]
    · have h' : j ≤ b := by omega
      have t : ¬ n ^ (b + 1) ∣ v := fun e =>
        h.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.succ_le_succ h')) e)
      simp only [scan, t, ↓reduceIte]
      exact ih h'

/-- Divisor-free maximal exponent `j = max {a ≤ log2 n + 1 : n^a ∣ v}`. -/
def index (n v : Nat) : Nat := scan n v (n.log2 + 1)

/-- Divisor-free strictly smaller cofactor `d = gcd(n, v / n^j)`. -/
def residual (n v : Nat) : Nat := Nat.gcd n (v / n ^ (index n v))

/-- Divisor-free reduced optimal square `M(d)^2 = (v / n^j) / d^(j - 2)`. -/
def reduced (n v : Nat) : Nat := (v / n ^ (index n v)) / residual n v ^ (index n v - 2)

/-- One-step correctness of divisor-free block extraction for every `n > 1`. -/
theorem extracted {v : Nat} (hn : 1 < n) (hv : OptimalSq n v) :
    ∃ p k d, Prime p ∧ (∀ q, Prime q → q ∣ d → q < p) ∧
      n = p ^ (k + 1) * d ∧ 0 < d ∧ d < n ∧
      index n v = k + 2 ∧ residual n v = d ∧ OptimalSq d (reduced n v) := by
  have hn0 := Nat.lt_trans Nat.zero_lt_one hn
  obtain ⟨z, hz, hs⟩ := down_exists hn0
  obtain ⟨e, he, rfl⟩ := hv
  have ev := optimal_unique he (realizes_min hz hs)
  subst e
  obtain ⟨l, h⟩ := route_to_one.mp hz
  cases z with
  | nil => simp [prod] at h; omega
  | cons p u =>
    have hp := l p List.mem_cons_self
    obtain ⟨k, w, eb, sw, lw, less⟩ := strip hs l
    have absent : p ∉ w := fun m => Nat.lt_irrefl p (less _ m)
    have h' : n = p ^ (k + 1) * prod w := by rw [h, eb, block_prod]
    have small : prod w < n := by rw [h']; exact drop_block _ hp lw
    have le : k + 1 ≤ n.log2 := by
      have len : (p :: u).length ≤ n.log2 :=
        (Nat.le_log2 (Nat.ne_of_gt hn0)).mpr (by rw [h]; exact length_bound l)
      rw [eb] at len
      simp [prefixBlock] at len
      omega
    have e : score (p :: u) ^ 2 = n ^ (k + 2) * (prod w ^ k * score w ^ 2) := by
      rw [h, eb, block_identity]
    have gcd : Nat.gcd n (prod w ^ k * score w ^ 2) = prod w := by
      rw [h']; exact gcd_tail k hp lw absent
    have nd : ¬ n ∣ (prod w ^ k * score w ^ 2) := by
      intro hd
      rw [Nat.gcd_eq_left hd] at gcd
      omega
    obtain ⟨last, div⟩ := last_of_eq hn0 e nd
    have idx : index n (score (p :: u) ^ 2) = k + 2 :=
      scan_correct last (Nat.succ_le_succ le)
    have res : residual n (score (p :: u) ^ 2) = prod w := by
      rw [residual, idx, div, gcd]
    refine ⟨p, k, prod w, hp, fun q hq hd => less q (prime_hits hq lw hd), h',
      prod_pos lw, small, idx, res, score w, realizes_min (route_to_one.mpr ⟨lw, rfl⟩) sw, ?_⟩
    rw [reduced, res, idx, div, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (prod_pos lw))

/-- Bounded-fuel divisor-free decoder emitting `(p^μ, μ)` pairs in strictly decreasing prime order. -/
def unpackAux : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, n, v =>
    if n ≤ 1 then [] else
      let d := residual n v
      (n / d, index n v - 1) :: unpackAux fuel d (reduced n v)

/-- Complete divisor-free prime-power decoder from `(n, M(n)^2)` alone. -/
def unpack (n v : Nat) : List (Nat × Nat) := unpackAux n.log2 n v

/-- Certified descending prime-power factorization list `[(p_1^μ_1, μ_1), ...]`. -/
inductive Encodes : Nat → List (Nat × Nat) → Prop
  | done : Encodes 1 []
  | block {n p k d : Nat} {bs : List (Nat × Nat)}
      (hp : Prime p) (factor : n = p ^ (k + 1) * d)
      (small : ∀ q, Prime q → q ∣ d → q < p) (rest : Encodes d bs) :
      Encodes n ((p ^ (k + 1), k + 1) :: bs)

/-- Bit-length drops by at least `1` after stripping a maximal prime-power block. -/
theorem lower_log {k : Nat} (hp : Prime p) (hd : 0 < d) (he : n = p ^ (k + 1) * d) :
    d.log2 + 1 ≤ n.log2 := by
  have hn : 0 < n := by rw [he]; exact Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hd
  apply (Nat.le_log2 (Nat.ne_of_gt hn)).mpr
  rw [Nat.pow_succ', he]
  have h := Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one hp.1) (show 1 ≤ k + 1 by omega)
  rw [Nat.pow_one] at h
  exact Nat.mul_le_mul (Nat.le_trans hp.1 h) (Nat.log2_self_le (Nat.ne_of_gt hd))

/-- Fuel-parametrized correctness of `unpackAux`. -/
theorem unpack_correct_aux {fuel v : Nat} (hn : 0 < n) (hv : OptimalSq n v)
    (hl : n.log2 ≤ fuel) : Encodes n (unpackAux fuel n v) := by
  induction fuel generalizing n v with
  | zero =>
    have b : n < 2 ^ 1 := (Nat.log2_lt (Nat.ne_of_gt hn)).mp (by omega)
    have n1 : n = 1 := by omega
    subst n
    exact .done
  | succ f ih =>
    rw [unpackAux]
    split
    · have e : n = 1 := by omega
      subst n; exact .done
    · obtain ⟨p, k, d, hp, sm, e, hd, _, ix, res, red⟩ := extracted (by omega) hv
      have dl := lower_log hp hd e
      have div : n / d = p ^ (k + 1) := Nat.div_eq_of_eq_mul_left hd e
      simp only [res, ix, div]
      exact .block hp e sm (ih hd red (by omega))

/-- Main polynomial-equivalence decoder theorem: `unpack n (M(n)^2)` certifies the complete
descending prime-power factorization of every `n > 0`. -/
theorem unpack_correct {v : Nat} (hn : 0 < n) (hv : OptimalSq n v) :
    Encodes n (unpack n v) := unpack_correct_aux hn hv (Nat.le_refl _)

/-- 1-bit threshold toll indicator `1` if `a > t`, else `0`. -/
def toll (t a : Nat) : Nat := if t < a then 1 else 0

/-- 1-bit optimal toll predicate: some divisor route incurs toll at most `1`. -/
def Hit (n t : Nat) : Prop := ∃ z, Route n 1 z ∧ work (toll t) z ≤ 1

/-- Any route starting at or below `t` incurs zero toll. -/
theorem toll_zero {t : Nat} (hw : Labels w) (h : prod w ≤ t) : work (toll t) w = 0 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have k : prod w ≤ prod (p :: w) := by
      simpa [prod] using Nat.mul_le_mul_right (prod w)
        (Nat.le_of_lt (hw p List.mem_cons_self).1)
    rw [work, ih (tail_labels hw) (Nat.le_trans k h), toll]
    have hnot : ¬ t < prod (p :: w) := Nat.not_lt.mpr h
    simp [hnot]

/-- For a route starting above `t`, total toll is at most `1` iff the very first remainder is `≤ t`. -/
theorem toll_first {t : Nat} (ht : 0 < t) (hw : Labels (p :: w))
    (h : t < prod (p :: w)) : work (toll t) (p :: w) ≤ 1 ↔ prod w ≤ t := by
  simp only [work, toll, h, ↓reduceIte]
  constructor
  · intro small
    cases w with
    | nil => exact ht
    | cons q u =>
      apply Nat.le_of_not_lt
      intro lt
      simp only [work, toll, lt, ↓reduceIte] at small
      omega
  · intro less
    rw [toll_zero (tail_labels hw) less]
    exact Nat.le_refl _

/-- Exact 1-bit optimal toll theorem: for every `n > 1`, `Hit n t ↔ n / p_max(n) ≤ t`
for all `0 < t < n`. -/
theorem hit_reveals (hn : 1 < n) :
    ∃ p, Prime p ∧ p ∣ n ∧ (∀ q, Prime q → q ∣ n → q ≤ p) ∧
      ∀ t : Nat, 0 < t → t < n → (Hit n t ↔ n / p ≤ t) := by
  obtain ⟨z, hz, hs⟩ := down_exists (Nat.lt_trans Nat.zero_lt_one hn)
  obtain ⟨l, e⟩ := route_to_one.mp hz
  cases z with
  | nil => simp [prod] at e; omega
  | cons p w =>
    have hp := l p List.mem_cons_self
    have pn : n = p * prod w := e
    refine ⟨p, hp, by rw [pn]; exact Nat.dvd_mul_right _ _, ?_, ?_⟩
    · intro q hq hdiv
      rw [e] at hdiv
      rcases List.mem_cons.mp (prime_hits hq l hdiv) with eq | mem
      · exact Nat.le_of_eq eq
      · exact (List.pairwise_cons.mp hs).1 q mem
    · intro t ht htn
      have hh := toll_first ht l (show t < prod (p :: w) by rwa [← e])
      rw [Nat.div_eq_of_eq_mul_right (Nat.lt_trans Nat.zero_lt_one hp.1) pn]
      constructor
      · rintro ⟨u, hu, b⟩
        have m := (best_at_every_step hz hs hu).2.2 (toll t) (by
          intro a b h
          unfold toll
          split <;> split <;> omega)
        exact hh.mp (Nat.le_trans m b)
      · exact fun h => ⟨_, hz, hh.mpr h⟩

end TwoBeacons.Route
