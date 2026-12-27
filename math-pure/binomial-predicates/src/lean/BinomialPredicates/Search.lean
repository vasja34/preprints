module
public import BinomialPredicates.Staircase

@[expose] public section
namespace BinomialPredicates

abbrev QueryTrace := List (ℕ × ℕ)

structure SearchPath where
  out : ℕ
  qs : QueryTrace

def askStep (n k : ℕ) (r : SearchPath) : SearchPath := ⟨r.out, (n, k) :: r.qs⟩

/-- Binary search on the half-open interval `(a, a + 2^d]`. -/
def bisect (s : Sensor) (n : ℕ) : ℕ → ℕ → SearchPath
  | 0, a => ⟨a + 1, []⟩
  | d + 1, a =>
    let k := a + 2 ^ d
    askStep n k (bisect s n d (if s n k then a else k))

/-- Sharp doubling-minus-one sweep: probes `k_t = 2^(t+1) - 1`, then bisects `(2^t - 1, 2^(t+1) - 1]`. -/
def sweepSharp (s : Sensor) (n : ℕ) : ℕ → ℕ → SearchPath
  | 0, _ => ⟨0, []⟩
  | f + 1, t =>
    let k := 2 ^ (t + 1) - 1
    askStep n k (if s n k then bisect s n t (2 ^ t - 1) else sweepSharp s n f (t + 1))

def locateSharp (s : Sensor) (n : ℕ) : SearchPath := sweepSharp s n n.size 1

/-- Bounded safe-window locator on `[2, 2^(r+1) - 1]`: `r - 1` doubling probes then `r` bisections. -/
def sweepBounded (s : Sensor) (n : ℕ) : ℕ → ℕ → SearchPath
  | 0, t => bisect s n t (2 ^ t - 1)
  | f + 1, t =>
    let k := 2 ^ (t + 1) - 1
    askStep n k (if s n k then bisect s n t (2 ^ t - 1) else sweepBounded s n f (t + 1))

def locateBounded (s : Sensor) (n r : ℕ) : SearchPath := sweepBounded s n (r - 1) 1

def TraceInRange (n : ℕ) (t : QueryTrace) : Prop :=
  ∀ x ∈ t, 2 ≤ x.1 ∧ x.1 ≤ n ∧ x.2 < 2 * x.1.minFac

theorem prepend_in_range {n k : ℕ} {t : QueryTrace} (hn : 2 ≤ n) (hk : k < 2 * n.minFac)
    (h : TraceInRange n t) : TraceInRange n ((n, k) :: t) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h'
  · exact ⟨hn, le_rfl, hk⟩
  · exact h _ h'

theorem bisect_spec (s : Sensor) (hs : SafeValid s) (n d a : ℕ) (hn : 2 ≤ n)
    (lo : a < n.minFac) (hi : n.minFac ≤ a + 2 ^ d) (safe : a + 2 ^ d < 2 * n.minFac) :
    (bisect s n d a).out = n.minFac ∧ (bisect s n d a).qs.length = d ∧
      TraceInRange n (bisect s n d a).qs := by
  induction d generalizing a with
  | zero =>
    simp only [bisect, pow_zero] at *
    exact ⟨by omega, rfl, by simp [TraceInRange]⟩
  | succ d ih =>
    rw [pow_succ] at hi safe
    have hk : a + 2 ^ d < 2 * n.minFac := by omega
    have e := hs _ _ hn hk
    let a' := if s n (a + 2 ^ d) then a else a + 2 ^ d
    have sub : a' < n.minFac ∧ n.minFac ≤ a' + 2 ^ d ∧ a' + 2 ^ d < 2 * n.minFac := by
      unfold a'
      split
      · have u := e.mp (by assumption); omega
      · have u := mt e.mpr (by assumption); omega
    obtain ⟨h1, h2, h3⟩ := ih a' sub.1 sub.2.1 sub.2.2
    exact ⟨h1, congrArg Nat.succ h2, prepend_in_range hn hk h3⟩

theorem sweep_sharp_spec (s : Sensor) (hs : SafeValid s) (n f t : ℕ) (hn : 2 ≤ n)
    (ht : 1 ≤ t) (lo : 2 ^ t ≤ n.minFac) (hi : n.minFac < 2 ^ (t + f)) :
    (sweepSharp s n f t).out = n.minFac ∧
      (sweepSharp s n f t).qs.length + t = 2 * (n.minFac.size - 1) + 1 ∧
      TraceInRange n (sweepSharp s n f t).qs := by
  induction f generalizing t with
  | zero =>
    rw [Nat.add_zero] at hi
    omega
  | succ f ih =>
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hk : 2 ^ (t + 1) - 1 < 2 * n.minFac := by rw [pow_succ]; omega
    have e := hs _ _ hn hk
    simp only [sweepSharp, askStep, List.length_cons]
    split
    · have u : n.minFac ≤ 2 ^ (t + 1) - 1 := e.mp (by assumption)
      have hlt : n.minFac < 2 ^ (t + 1) := by
        have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
        omega
      have hsize : n.minFac.size = t + 1 := by
        have h1 : t < n.minFac.size := Nat.lt_size.mpr lo
        have h2 : n.minFac.size ≤ t + 1 := Nat.size_le.mpr hlt
        omega
      have hspan : 2 ^ t - 1 + 2 ^ t = 2 ^ (t + 1) - 1 := by rw [pow_succ]; omega
      obtain ⟨h1, h2, h3⟩ := bisect_spec s hs n t (2 ^ t - 1) hn (by omega) (by omega) (by omega)
      exact ⟨h1, by omega, prepend_in_range hn hk h3⟩
    · have hgt : 2 ^ (t + 1) ≤ n.minFac := by
        have a := mt e.mpr (by assumption)
        have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
        omega
      rw [show t + (f + 1) = t + 1 + f by omega] at hi
      obtain ⟨h1, h2, h3⟩ := ih (t + 1) (by omega) hgt hi
      exact ⟨h1, by omega, prepend_in_range hn hk h3⟩

/-- Sharp doubling-minus-one locator: exact `2 * (n.minFac.size - 1)` safe queries for every `n ≥ 2`. -/
theorem locate_sharp_spec (s : Sensor) (hs : SafeValid s) (n : ℕ) (hn : 2 ≤ n) :
    (locateSharp s n).out = n.minFac ∧
      (locateSharp s n).qs.length = 2 * (n.minFac.size - 1) ∧
      TraceInRange n (locateSharp s n).qs := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have hi : n.minFac < 2 ^ (1 + n.size) := by
    calc
      n.minFac ≤ n := Nat.minFac_le (by omega)
      _ < 2 ^ n.size := Nat.lt_size_self n
      _ ≤ 2 ^ (1 + n.size) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨h1, h2, h3⟩ := sweep_sharp_spec s hs n n.size 1 hn le_rfl (by simpa using hp) hi
  unfold locateSharp
  exact ⟨h1, by omega, h3⟩

theorem sweep_bounded_spec (s : Sensor) (hs : SafeValid s) (n f t : ℕ) (hn : 2 ≤ n)
    (ht : 1 ≤ t) (lo : 2 ^ t ≤ n.minFac) (hi : n.minFac < 2 ^ (t + f + 1)) :
    (sweepBounded s n f t).out = n.minFac ∧
      (sweepBounded s n f t).qs.length ≤ 2 * (t + f) - t ∧
      TraceInRange n (sweepBounded s n f t).qs := by
  induction f generalizing t with
  | zero =>
    simp only [Nat.add_zero] at hi
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hspan : 2 ^ t - 1 + 2 ^ t = 2 ^ (t + 1) - 1 := by rw [pow_succ]; omega
    have hlt2 : 2 ^ t - 1 + 2 ^ t < 2 * n.minFac := by rw [hspan, pow_succ]; omega
    have hhi : n.minFac ≤ 2 ^ t - 1 + 2 ^ t := by
      have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      rw [hspan]; omega
    obtain ⟨h1, h2, h3⟩ := bisect_spec s hs n t (2 ^ t - 1) hn (by omega) hhi hlt2
    simp only [sweepBounded]
    exact ⟨h1, by omega, h3⟩
  | succ f ih =>
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hk : 2 ^ (t + 1) - 1 < 2 * n.minFac := by rw [pow_succ]; omega
    have e := hs _ _ hn hk
    simp only [sweepBounded, askStep, List.length_cons]
    split
    · have u : n.minFac ≤ 2 ^ (t + 1) - 1 := e.mp (by assumption)
      have hspan : 2 ^ t - 1 + 2 ^ t = 2 ^ (t + 1) - 1 := by rw [pow_succ]; omega
      obtain ⟨h1, h2, h3⟩ := bisect_spec s hs n t (2 ^ t - 1) hn (by omega) (by omega) (by omega)
      exact ⟨h1, by omega, prepend_in_range hn hk h3⟩
    · have hgt : 2 ^ (t + 1) ≤ n.minFac := by
        have a := mt e.mpr (by assumption)
        have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
        omega
      rw [show t + (f + 1) + 1 = t + 1 + f + 1 by omega] at hi
      obtain ⟨h1, h2, h3⟩ := ih (t + 1) (by omega) hgt hi
      exact ⟨h1, by omega, prepend_in_range hn hk h3⟩

/-- Bounded safe-window locator attains `2 * r - 1` safe queries on `[2, 2^(r+1) - 1]`. -/
theorem locate_bounded_spec (s : Sensor) (hs : SafeValid s) (n r : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hi : n.minFac < 2 ^ (r + 1)) :
    (locateBounded s n r).out = n.minFac ∧
      (locateBounded s n r).qs.length ≤ 2 * r - 1 ∧
      TraceInRange n (locateBounded s n r).qs := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have heq : 1 + (r - 1) + 1 = r + 1 := by omega
  obtain ⟨h1, h2, h3⟩ := sweep_bounded_spec s hs n (r - 1) 1 hn le_rfl (by simpa using hp) (by rwa [heq])
  unfold locateBounded
  exact ⟨h1, by omega, h3⟩

structure FactorResult where
  factors : List ℕ
  trace : QueryTrace

def runFactor (s : Sensor) : ℕ → ℕ → FactorResult
  | 0, _ => ⟨[], []⟩
  | f + 1, n =>
    if n < 2 then ⟨[], []⟩
    else
      let z := locateSharp s n
      let w := runFactor s f (n / z.out)
      ⟨z.out :: w.factors, z.qs ++ w.trace⟩

def factorSharp (s : Sensor) (n : ℕ) : FactorResult := runFactor s n.size n

theorem size_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a.size + b.size ≤ (a * b).size + 1 := by
  have h1 := Nat.size_pos.mpr ha
  have h2 := Nat.size_pos.mpr hb
  have v := Nat.mul_le_mul
    (Nat.lt_size.mp (show a.size - 1 < a.size by omega))
    (Nat.lt_size.mp (show b.size - 1 < b.size by omega))
  rw [← pow_add] at v
  have := Nat.lt_size.mpr v
  omega

def CorrectSharp (n : ℕ) (r : FactorResult) : Prop :=
  r.factors.prod = n ∧ (∀ p ∈ r.factors, Nat.Prime p) ∧
  r.trace.length ≤ 2 * (n.size - 1) ∧ TraceInRange n r.trace ∧
  r.factors.length ≤ n.size - 1

theorem run_factor_spec (s : Sensor) (hs : SafeValid s) (fuel n : ℕ)
    (hn : 0 < n) (hf : n.size ≤ fuel) : CorrectSharp n (runFactor s fuel n) := by
  induction fuel generalizing n with
  | zero => have := Nat.size_pos.mpr hn; omega
  | succ f ih =>
    by_cases h : n < 2
    · have e : n = 1 := by omega
      subst n
      simp [runFactor, CorrectSharp, TraceInRange, Nat.size_one]
    have h2 : 2 ≤ n := by omega
    obtain ⟨answer, cnt, safe⟩ := locate_sharp_spec s hs n h2
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have d := n.minFac_dvd
    have prod := Nat.mul_div_cancel' d
    have qpos : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le hn) hp.pos
    have dec := size_mul_le n.minFac (n / n.minFac) hp.pos qpos
    rw [prod] at dec
    have ge : 1 < n.minFac.size := Nat.lt_size.mpr hp.two_le
    have qsize : 1 ≤ (n / n.minFac).size := Nat.size_pos.mpr qpos
    obtain ⟨hprod, hpr, len, tok, flen⟩ := ih (n / n.minFac) qpos (by omega)
    simp only [runFactor, h, ↓reduceIte, CorrectSharp, answer, List.prod_cons, List.length_append,
      List.length_cons, hprod, prod]
    refine ⟨True.intro, ?_, by omega, ?_, by omega⟩
    · intro p hmem
      rcases List.mem_cons.mp hmem with eq | rest
      · exact eq.symm ▸ hp
      · exact hpr p rest
    · intro x hx
      rcases List.mem_append.mp hx with left | right
      · exact safe x left
      · obtain ⟨a, b, c⟩ := tok x right
        exact ⟨a, le_trans b (Nat.div_le_self _ _), c⟩

/-- Complete factorization of any `n ≥ 1` in at most `2 * (b(n) - 1)` safe 1-bit binomial queries. -/
theorem factor_sharp_complete (n : ℕ) (hn : 0 < n) :
    CorrectSharp n (factorSharp binomSensor n) :=
  run_factor_spec binomSensor binom_sensor_valid n.size n hn le_rfl

theorem factor_sharp_fac_complete (n : ℕ) (hn : 0 < n) :
    CorrectSharp n (factorSharp facSensor n) :=
  run_factor_spec facSensor fac_sensor_valid n.size n hn le_rfl

/-! ### Exact non-asymptotic minimax lower bounds for safe-window threshold trees -/

/-- Adaptive binary decision tree querying integer thresholds `k` with yes/no answer `θ ≤ k`. -/
inductive ThresholdTree where
  | leaf : ℕ → ThresholdTree
  | node : ℕ → ThresholdTree → ThresholdTree → ThresholdTree

/-- Evaluate a threshold tree on hidden threshold `θ` using `decide (θ ≤ k)`. -/
def ThresholdTree.eval (θ : ℕ) : ThresholdTree → ℕ
  | .leaf z => z
  | .node k no yes => if θ ≤ k then yes.eval θ else no.eval θ

/-- Number of queries executed on hidden threshold `θ`. -/
def ThresholdTree.depthOn (θ : ℕ) : ThresholdTree → ℕ
  | .leaf _ => 0
  | .node k no yes => 1 + if θ ≤ k then yes.depthOn θ else no.depthOn θ

/-- Worst-case depth of a threshold tree. -/
def ThresholdTree.maxDepth : ThresholdTree → ℕ
  | .leaf _ => 0
  | .node _ no yes => 1 + max no.maxDepth yes.maxDepth

/-- Every query `k` executed on `θ` satisfies `k < 2 * θ`. -/
def ThresholdTree.safeOn (θ : ℕ) : ThresholdTree → Prop
  | .leaf _ => True
  | .node k no yes => k < 2 * θ ∧ if θ ≤ k then yes.safeOn θ else no.safeOn θ

/-- Collect all leaf outputs reachable at depth `≤ d`. -/
def ThresholdTree.leavesAtMost : ℕ → ThresholdTree → List ℕ
  | _, .leaf z => [z]
  | 0, .node _ _ _ => []
  | d + 1, .node _ no yes => no.leavesAtMost d ++ yes.leavesAtMost d

theorem leaves_at_most_length (d : ℕ) (t : ThresholdTree) :
    (t.leavesAtMost d).length ≤ 2 ^ d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf z => simp [ThresholdTree.leavesAtMost]
    | node k no yes => simp [ThresholdTree.leavesAtMost]
  | succ d ih =>
    cases t with
    | leaf z =>
      have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      simpa [ThresholdTree.leavesAtMost] using this
    | node k no yes =>
      simp only [ThresholdTree.leavesAtMost, List.length_append, pow_succ]
      have h1 := ih no
      have h2 := ih yes
      omega

theorem eval_mem_leaves_at_most (t : ThresholdTree) (θ d : ℕ) (hd : t.depthOn θ ≤ d) :
    t.eval θ ∈ t.leavesAtMost d := by
  induction t generalizing d with
  | leaf z => simp [ThresholdTree.eval, ThresholdTree.leavesAtMost]
  | node k no yes ihn ihy =>
    cases d with
    | zero => simp [ThresholdTree.depthOn] at hd
    | succ d =>
      simp only [ThresholdTree.eval, ThresholdTree.depthOn, ThresholdTree.leavesAtMost,
        List.mem_append] at *
      split_ifs at *
      · exact Or.inr (ihy d (by omega))
      · exact Or.inl (ihn d (by omega))

theorem list_nodup_subset_length {α : Type*} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have hy : x ∈ ys := hsub (List.mem_cons.mpr (.inl rfl))
    have hsub' : xs ⊆ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun e => hx (e ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub (List.mem_cons.mpr (.inr hz)))
    have hlen := ih hxs hsub'
    rw [List.length_erase_of_mem hy] at hlen
    have hpos := List.length_pos_of_mem hy
    rw [List.length_cons]
    omega

/-- After `m` steps along the all-`false` spine of a safe tree, every target `θ ≥ 2^m * L`
    follows the `no` branch for `m` steps and lands on `t.spine m`. -/
def ThresholdTree.spine : ℕ → ThresholdTree → ThresholdTree
  | 0, t => t
  | _ + 1, .leaf z => .leaf z
  | m + 1, .node _ no _ => no.spine m

theorem spine_step_lower (m L : ℕ) (hL : 1 ≤ L) (t : ThresholdTree)
    (hsafe : ∀ θ, L ≤ θ → θ < 2 ^ m * L → t.safeOn θ)
    (hdist : ∀ θ, L ≤ θ → θ ≤ 2 ^ m * L → t.eval θ = θ) :
    ∀ θ, 2 ^ m * L ≤ θ →
      t.eval θ = (t.spine m).eval θ ∧ t.depthOn θ = m + (t.spine m).depthOn θ := by
  induction m generalizing L t with
  | zero =>
    intro θ _
    simp [ThresholdTree.spine]
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2L : 2 * L ≤ 2 ^ (m + 1) * L := by
      rw [pow_succ]
      have : 2 ≤ 2 ^ m * 2 := by omega
      exact Nat.mul_le_mul_right L this
    cases t with
    | leaf z =>
      have h1 := hdist L le_rfl (by omega)
      have h2 := hdist (L + 1) (by omega) (by omega)
      simp [ThresholdTree.eval] at h1 h2
      omega
    | node k no yes =>
      have hk : k < 2 * L := (hsafe L le_rfl (by omega)).1
      have hno_safe : ∀ θ, 2 * L ≤ θ → θ < 2 ^ m * (2 * L) → no.safeOn θ := by
        intro θ hlo hhi
        have hlt : θ < 2 ^ (m + 1) * L := by rw [pow_succ]; nlinarith
        have hnk : ¬ θ ≤ k := by omega
        have hs := (hsafe θ (by omega) hlt).2
        simp only [hnk, ↓reduceIte] at hs
        exact hs
      have hno_dist : ∀ θ, 2 * L ≤ θ → θ ≤ 2 ^ m * (2 * L) → no.eval θ = θ := by
        intro θ hlo hhi
        have hle : θ ≤ 2 ^ (m + 1) * L := by rw [pow_succ]; nlinarith
        have hnk : ¬ θ ≤ k := by omega
        have hd := hdist θ (by omega) hle
        simp only [ThresholdTree.eval, hnk, ↓reduceIte] at hd
        exact hd
      intro θ hθ
      have hθ' : 2 ^ m * (2 * L) ≤ θ := by rw [pow_succ] at hθ; nlinarith
      obtain ⟨he, hd⟩ := ih (2 * L) (by omega) no hno_safe hno_dist θ hθ'
      have hge : 2 * L ≤ θ := le_trans h2L hθ
      have hnk : ¬ θ ≤ k := by omega
      simp only [ThresholdTree.spine, ThresholdTree.eval, ThresholdTree.depthOn, hnk, ↓reduceIte]
      exact ⟨he, by omega⟩

/-- If an execution output is missing from `u.leavesAtMost d`, at most `2^d - 1` leaves fit. -/
theorem leaves_at_most_lt_of_missing (d : ℕ) (u : ThresholdTree) (w : ℕ)
    (hmiss : u.eval w ∉ u.leavesAtMost d) :
    (u.leavesAtMost d).length + 1 ≤ 2 ^ d := by
  induction d generalizing u with
  | zero =>
    cases u with
    | leaf z =>
      exact False.elim (hmiss (by simp [ThresholdTree.eval, ThresholdTree.leavesAtMost]))
    | node k no yes =>
      simp [ThresholdTree.leavesAtMost]
  | succ d ih =>
    cases u with
    | leaf z =>
      exact False.elim (hmiss (by simp [ThresholdTree.eval, ThresholdTree.leavesAtMost]))
    | node k no yes =>
      simp only [ThresholdTree.eval, ThresholdTree.leavesAtMost, List.mem_append,
        List.length_append, pow_succ] at *
      by_cases hw : w ≤ k
      · simp only [hw, ↓reduceIte] at hmiss
        have h1 := leaves_at_most_length d no
        have h2 := ih yes (fun hm => hmiss (Or.inr hm))
        omega
      · simp only [hw, ↓reduceIte] at hmiss
        have h1 := ih no (fun hm => hmiss (Or.inl hm))
        have h2 := leaves_at_most_length d yes
        omega

/-- Exact minimax lower bound for bounded safe-window search on `[2, 2^(r+1) - 1]`: `2*r - 1`. -/
theorem safe_bounded_lower (r : ℕ) (hr : 1 ≤ r) (t : ThresholdTree)
    (hsafe : ∀ θ, 2 ≤ θ → θ < 2 ^ (r + 1) → t.safeOn θ)
    (hdist : ∀ θ, 2 ≤ θ → θ < 2 ^ (r + 1) → t.eval θ = θ) :
    ∃ θ, 2 ^ r ≤ θ ∧ θ < 2 ^ (r + 1) ∧ 2 * r - 1 ≤ t.depthOn θ := by
  by_contra hall
  push Not at hall
  have hpow : 2 ^ (r - 1) * 2 = 2 ^ r := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  have h2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hlt_pow : 2 ^ r < 2 ^ (r + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
  have hspine := spine_step_lower (r - 1) 2 (by decide) t
    (fun θ h1 h2 => hsafe θ h1 (by rw [hpow] at h2; omega))
    (fun θ h1 h2 => hdist θ h1 (by rw [hpow] at h2; omega))
  set u := t.spine (r - 1)
  let xs : List ℕ := (List.range (2 ^ r)).map (· + 2 ^ r)
  have hnd : xs.Nodup :=
    (List.nodup_range).map (fun a b h => by omega)
  have hsub : xs ⊆ u.leavesAtMost (r - 1) := by
    intro θ hθ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hθ
    have hjlt : j < 2 ^ r := List.mem_range.mp hj
    have hθlo : 2 ^ r ≤ j + 2 ^ r := by omega
    have hθhi : j + 2 ^ r < 2 ^ (r + 1) := by rw [pow_succ]; omega
    obtain ⟨he, hd⟩ := hspine (j + 2 ^ r) (by rw [hpow]; exact hθlo)
    have hdep := hall (j + 2 ^ r) hθlo hθhi
    have hev : u.eval (j + 2 ^ r) = j + 2 ^ r := by
      rw [← he]; exact hdist _ (by omega) hθhi
    rw [← hev]
    exact eval_mem_leaves_at_most u (j + 2 ^ r) (r - 1) (by omega)
  have hlen := list_nodup_subset_length hnd hsub
  have hcap := leaves_at_most_length (r - 1) u
  have hxs : xs.length = 2 ^ r := by simp [xs]
  have hpos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  omega

/-- Exact minimax lower bound for unbounded safe-window search (even on `[2, 2^(r+1)]`): `2*r`. -/
theorem safe_unbounded_lower (r : ℕ) (hr : 1 ≤ r) (t : ThresholdTree)
    (hsafe : ∀ θ, 2 ≤ θ → θ ≤ 2 ^ (r + 1) → t.safeOn θ)
    (hdist : ∀ θ, 2 ≤ θ → θ ≤ 2 ^ (r + 1) → t.eval θ = θ) :
    ∃ θ, 2 ^ r ≤ θ ∧ θ < 2 ^ (r + 1) ∧ 2 * r ≤ t.depthOn θ := by
  by_contra hall
  push Not at hall
  have hpow : 2 ^ (r - 1) * 2 = 2 ^ r := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  have h2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hspine := spine_step_lower (r - 1) 2 (by decide) t
    (fun θ h1 h2 => hsafe θ h1 (by rw [hpow] at h2; rw [pow_succ]; omega))
    (fun θ h1 h2 => hdist θ h1 (by rw [hpow] at h2; rw [pow_succ]; omega))
  set u := t.spine (r - 1)
  let xs : List ℕ := (List.range (2 ^ r)).map (· + 2 ^ r)
  have hnd : xs.Nodup :=
    (List.nodup_range).map (fun a b h => by omega)
  have hsub : xs ⊆ u.leavesAtMost r := by
    intro θ hθ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hθ
    have hjlt : j < 2 ^ r := List.mem_range.mp hj
    have hθlo : 2 ^ r ≤ j + 2 ^ r := by omega
    have hθhi : j + 2 ^ r < 2 ^ (r + 1) := by rw [pow_succ]; omega
    obtain ⟨he, hd⟩ := hspine (j + 2 ^ r) (by rw [hpow]; exact hθlo)
    have hdep := hall (j + 2 ^ r) hθlo hθhi
    have hev : u.eval (j + 2 ^ r) = j + 2 ^ r := by
      rw [← he]; exact hdist _ (by omega) hθhi.le
    rw [← hev]
    exact eval_mem_leaves_at_most u (j + 2 ^ r) r (by omega)
  have htop_eval : u.eval (2 ^ (r + 1)) = 2 ^ (r + 1) := by
    obtain ⟨he, _⟩ := hspine (2 ^ (r + 1)) (by rw [hpow, pow_succ]; omega)
    rw [← he]
    exact hdist (2 ^ (r + 1)) (by rw [pow_succ]; omega) le_rfl
  by_cases hmem : 2 ^ (r + 1) ∈ u.leavesAtMost r
  · have hnotmem : 2 ^ (r + 1) ∉ xs := by
      intro hm
      obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
      have hjlt : j < 2 ^ r := List.mem_range.mp hj
      rw [pow_succ] at heq
      omega
    have hnd' : (2 ^ (r + 1) :: xs).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
    have hsub' : (2 ^ (r + 1) :: xs) ⊆ u.leavesAtMost r := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h'
      · exact hmem
      · exact hsub h'
    have hlen := list_nodup_subset_length hnd' hsub'
    have hcap := leaves_at_most_length r u
    simp [xs] at hlen
    omega
  · have hcap := leaves_at_most_lt_of_missing r u (2 ^ (r + 1)) (by rwa [htop_eval])
    have hlen := list_nodup_subset_length hnd hsub
    simp [xs] at hlen
    omega

end BinomialPredicates
