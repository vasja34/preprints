module

@[expose] public section
namespace TwoBeacons.Route

/-!
# Divisor Paths, Local Multiplicity, and Observable Return Periods

Pure core-Lean formalization (zero external math imports) of saturated
descending chains in the divisibility lattice on positive natural numbers,
unique prime-multiset factorization up to permutation, and additive return
periods `period n a = n / gcd(a, n)`.
-/

/-- Elementary primality predicate on `Nat`. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Covering relation in the divisibility lattice: `n` covers `m`. -/
def Cover (n m : Nat) : Prop :=
  0 < m ∧ m < n ∧ m ∣ n ∧ ∀ d : Nat, m ∣ d → d ∣ n → d = m ∨ d = n

/-- Product of a list of natural numbers. -/
def prod : List Nat → Nat
  | [] => 1
  | p :: w => p * prod w

/-- Every element of a label list is prime. -/
def Labels (w : List Nat) : Prop := ∀ p ∈ w, Prime p

/-- Saturated descending divisor route from `n` to `m` with prime step labels `w`. -/
inductive Route : Nat → Nat → List Nat → Prop
  | stop {m : Nat} (pos : 0 < m) : Route m m []
  | step {n m p : Nat} {w : List Nat} (hp : Prime p) (rest : Route n m w) :
      Route (p * n) m (p :: w)

variable {p n m a b : Nat} {w z : List Nat}

/-- Covering step equivalence: `m * p` covers `m` iff `p` is prime. -/
theorem cover_mul (hm : 0 < m) : Cover (m * p) m ↔ Prime p := by
  constructor
  · rintro ⟨_, lt, _, gap⟩
    refine ⟨Nat.lt_of_mul_lt_mul_left (by simpa using lt : m * 1 < m * p), ?_⟩
    intro d hd
    have e := gap (m * d) (Nat.dvd_mul_right m d) (Nat.mul_dvd_mul (Nat.dvd_refl m) hd)
    cases e with
    | inl h => exact .inl (Nat.mul_left_cancel hm (by simpa using h : m * d = m * 1))
    | inr h => exact .inr (Nat.mul_left_cancel hm h)
  · rintro ⟨lt, prime⟩
    refine ⟨hm, by simpa using Nat.mul_lt_mul_of_pos_left lt hm, Nat.dvd_mul_right _ _, ?_⟩
    rintro d ⟨k, rfl⟩ hd
    rcases prime k (Nat.dvd_of_mul_dvd_mul_left hm hd) with h | h
    · left; rw [h, Nat.mul_one]
    · right; rw [h]

/-- Characterization of covering steps via prime quotients. -/
theorem cover_iff : Cover n m ↔ 0 < m ∧ m ∣ n ∧ Prime (n / m) := by
  constructor
  · intro h
    have hdiv := h.2.2.1
    exact ⟨h.1, hdiv, (cover_mul h.1).mp (by rw [Nat.mul_div_cancel' hdiv]; exact h)⟩
  · rintro ⟨hm, hd, hp⟩
    have h := (cover_mul hm).mpr hp
    rwa [Nat.mul_div_cancel' hd] at h

/-- Euclid's lemma for `Prime`. -/
theorem prime_dvd_mul (hp : Prime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (a.gcd p) (Nat.gcd_dvd_right _ _) with h | h
  · have e := Nat.dvd_gcd hd (Nat.dvd_mul_right p b)
    rw [Nat.gcd_mul_right, h, Nat.one_mul] at e
    exact .inr e
  · exact .inl (h ▸ Nat.gcd_dvd_left a p : p ∣ a)

/-- Multiplicativity of `prod` under list concatenation. -/
theorem prod_append (w z : List Nat) : prod (w ++ z) = prod w * prod z := by
  induction w with
  | nil => simp [prod]
  | cons p w ih => simp [prod, ih, Nat.mul_assoc]

/-- Invariance of `prod` under list permutation. -/
theorem prod_perm (h : w.Perm z) : prod w = prod z := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [prod, ih]
  | swap p q tail => exact Nat.mul_left_comm q p (prod tail)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Positivity of the product of prime labels. -/
theorem prod_pos (h : Labels w) : 0 < prod w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons p w ih =>
    exact Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one (h p (by simp)).1)
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- Characterization of routes via prime labels and product factorization. -/
theorem route_iff : Route n m w ↔ 0 < m ∧ Labels w ∧ n = prod w * m := by
  constructor
  · intro h
    induction h with
    | stop pos => exact ⟨pos, by simp [Labels], by simp [prod]⟩
    | @step n m p w hp _ ih =>
      refine ⟨ih.1, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with h | h
        · exact h.symm ▸ hp
        · exact ih.2.1 q h
      · rw [ih.2.2, prod, Nat.mul_assoc]
  · rintro ⟨hm, hw, rfl⟩
    induction w with
    | nil => rw [prod, Nat.one_mul]; exact .stop hm
    | cons p w ih =>
      rw [prod, Nat.mul_assoc]
      exact .step (hw p (by simp)) (ih fun q hq => hw q (List.mem_cons_of_mem _ hq))

/-- First-step decomposition of a nonempty divisor route. -/
theorem first_step : Route n m (p :: w) ↔
    ∃ d, Cover n d ∧ n / d = p ∧ Route d m w := by
  constructor
  · intro h
    cases h with
    | @step d _ _ _ hp rest =>
      have ⟨hm, hw, he⟩ := route_iff.mp rest
      have hd : 0 < d := he.symm ▸ Nat.mul_pos (prod_pos hw) hm
      exact ⟨d, by rw [Nat.mul_comm]; exact (cover_mul hd).mpr hp, Nat.mul_div_cancel p hd, rest⟩
  · rintro ⟨d, g, rfl, rest⟩
    have c := cover_iff.mp g
    have r := Route.step c.2.2 rest
    rwa [Nat.div_mul_cancel c.2.1] at r

/-- Existence of prime factorization for every positive natural number. -/
theorem factor_exists (hn : 0 < n) : ∃ w, Labels w ∧ n = prod w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : n = 1
    · exact ⟨[], by simp [Labels], u⟩
    by_cases split : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · obtain ⟨d, hd, du, dn⟩ := split
      have dl := Nat.lt_of_le_of_ne (Nat.le_of_dvd hn hd) dn
      have dp := Nat.pos_of_dvd_of_pos hd hn
      obtain ⟨q, eq⟩ := hd
      have qp : 0 < q := Nat.pos_of_dvd_of_pos
        (show q ∣ n by rw [eq]; exact Nat.dvd_mul_left _ _) hn
      have ql : q < n := by
        rw [eq]
        simpa using Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) qp
      obtain ⟨w, hw, ew⟩ := ih d dl dp
      obtain ⟨z, hz, ez⟩ := ih q ql qp
      refine ⟨w ++ z, ?_, by rw [prod_append, eq, ew, ez]⟩
      intro p h
      exact (List.mem_append.mp h).elim (hw p) (hz p)
    · have hp : Prime n := by
        refine ⟨by omega, ?_⟩
        intro d hd
        by_cases h : d = 1
        · exact .inl h
        · exact .inr (Classical.byContradiction (fun hn' => split ⟨d, hd, h, hn'⟩))
      exact ⟨[n], by simpa [Labels] using hp, by simp [prod]⟩

/-- Reachability equivalence in the divisibility lattice. -/
theorem reachable : (∃ w, Route n m w) ↔ 0 < n ∧ 0 < m ∧ m ∣ n := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hm, h, rfl⟩ := route_iff.mp hw
    exact ⟨Nat.mul_pos (prod_pos h) hm, hm, Nat.dvd_mul_left _ _⟩
  · rintro ⟨hn, hm, hd⟩
    obtain ⟨w, hw, e⟩ := factor_exists (Nat.div_pos (Nat.le_of_dvd hn hd) hm)
    exact ⟨w, route_iff.mpr ⟨hm, hw, by rw [← e, Nat.div_mul_cancel hd]⟩⟩

/-- Any prime dividing a product of primes appears in the list. -/
theorem prime_hits (hp : Prime p) (hw : Labels w) : p ∣ prod w → p ∈ w := by
  induction w with
  | nil =>
    intro h
    exact False.elim ((Nat.ne_of_lt hp.1) (Nat.eq_one_of_dvd_one h).symm)
  | cons q w ih =>
    intro h
    rcases prime_dvd_mul hp (show p ∣ q * prod w from h) with hd | hd
    · rcases (hw q (by simp)).2 p hd with he | he
      · exact False.elim ((Nat.ne_of_lt hp.1) he.symm)
      · exact List.mem_cons.mpr (.inl he)
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hd)

/-- Prime-power multiplicity equals list count. -/
theorem power_rank (hp : Prime p) (hw : Labels w) (k : Nat) :
    p ^ k ∣ prod w ↔ k ≤ w.count p := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    have pos := Nat.lt_trans Nat.zero_lt_one hp.1
    rw [Nat.pow_succ']
    by_cases mem : p ∈ w
    · have h' : Labels (w.erase p) := fun q hq => hw q (List.mem_of_mem_erase hq)
      have e := prod_perm (List.perm_cons_erase mem)
      rw [e, prod]
      have rank := ih h'
      rw [List.count_erase_self] at rank
      have cp := List.count_pos_iff.mpr mem
      constructor
      · intro hd
        have := rank.mp (Nat.dvd_of_mul_dvd_mul_left pos hd)
        omega
      · intro hc
        exact Nat.mul_dvd_mul (Nat.dvd_refl _) (rank.mpr (by omega))
    · rw [List.count_eq_zero.mpr mem]
      constructor
      · intro hd
        exact False.elim (mem (prime_hits hp hw (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd)))
      · omega

/-- Quotient product identity along a route. -/
theorem quotient (h : Route n m w) : n / m = prod w := by
  obtain ⟨hm, _, rfl⟩ := route_iff.mp h
  exact Nat.mul_div_cancel _ hm

/-- Multiplicity rank along a route. -/
theorem path_rank (h : Route n m w) (hp : Prime p) (k : Nat) :
    p ^ k ∣ n / m ↔ k ≤ w.count p := by
  rw [quotient h]
  exact power_rank hp (route_iff.mp h).2.1 k

/-- Uniqueness of prime-label multisets across all routes between `n` and `m`. -/
theorem unique (h : Route n m w) (f : Route n m z) : w.Perm z := by
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp : Prime p
  · exact Nat.le_antisymm
      ((path_rank f hp _).mp ((path_rank h hp _).mpr (Nat.le_refl _)))
      ((path_rank h hp _).mp ((path_rank f hp _).mpr (Nat.le_refl _)))
  · have hw : p ∉ w := fun h' => hp ((route_iff.mp h).2.1 p h')
    have hz : p ∉ z := fun h' => hp ((route_iff.mp f).2.1 p h')
    rw [List.count_eq_zero.mpr hw, List.count_eq_zero.mpr hz]

/-- All routes from `n` to `m` are precisely the permutations of any single route. -/
theorem paths_are_permutations (h : Route n m w) : Route n m z ↔ w.Perm z := by
  constructor
  · exact unique h
  · intro e
    obtain ⟨hm, hw, en⟩ := route_iff.mp h
    exact route_iff.mpr ⟨hm, fun p hp => hw p (e.mem_iff.mpr hp), en.trans (by rw [prod_perm e])⟩

/-- Small witness showing two distinct label orders for `N = 6`. -/
theorem two_choices : Route 6 1 [2, 3] ∧ Route 6 1 [3, 2] ∧ [2, 3] ≠ [3, 2] := by
  have p2 : Prime 2 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have a := Nat.pos_of_dvd_of_pos hd (by decide)
    have b := Nat.le_of_dvd (by decide) hd
    omega
  have p3 : Prime 3 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have a := Nat.pos_of_dvd_of_pos hd (by decide)
    have b := Nat.le_of_dvd (by decide) hd
    have c : d ≠ 2 := fun he => (by decide : ¬ 2 ∣ 3) (he ▸ hd)
    omega
  exact ⟨.step p2 (.step p3 (.stop Nat.zero_lt_one)),
    .step p3 (.step p2 (.stop Nat.zero_lt_one)), by decide⟩

/-- Least positive return time of `x ↦ x + a (mod n)`: `period n a = n / gcd(a, n)`. -/
def period (n a : Nat) : Nat := n / Nat.gcd a n

/-- Factorization `n = gcd(a, n) * period n a`. -/
theorem period_eq (n a : Nat) : n = (Nat.gcd a n) * period n a :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

/-- Positivity of `period n a` for `n > 0`. -/
theorem period_pos (hn : 0 < n) (a : Nat) : 0 < period n a :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right a hn)

/-- Exact divisibility equivalence for return times. -/
theorem return_iff (hn : 0 < n) (a x : Nat) : n ∣ a * x ↔ period n a ∣ x := by
  constructor
  · intro h
    have e := Nat.dvd_gcd h (Nat.dvd_mul_right n x)
    rw [Nat.gcd_mul_right] at e
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right a hn)
    rwa [← period_eq]
  · intro h
    have e := Nat.mul_dvd_mul (Nat.gcd_dvd_left a n) h
    rwa [← period_eq] at e

/-- Minimality of the first return time. -/
theorem first_return (hn : 0 < n) (a : Nat) :
    0 < period n a ∧ n ∣ a * period n a ∧
      ∀ x : Nat, 0 < x → n ∣ a * x → period n a ≤ x :=
  ⟨period_pos hn a, (return_iff hn _ _).mpr (Nat.dvd_refl _),
   fun x hx hit => Nat.le_of_dvd hx ((return_iff hn a x).mp hit)⟩

/-- Kernel characterization in terms of multiples of `period n a`. -/
theorem kernel_labels (hn : 0 < n) (a x : Nat) :
    x < n ∧ n ∣ a * x ↔
      ∃ j, j < Nat.gcd a n ∧ x = period n a * j := by
  rw [return_iff hn]
  have e : period n a * Nat.gcd a n = n := by rw [Nat.mul_comm, ← period_eq]
  constructor
  · rintro ⟨lt, j, rfl⟩
    exact ⟨j, Nat.lt_of_mul_lt_mul_left (by rwa [e] : period n a * j < period n a * Nat.gcd a n), rfl⟩
  · rintro ⟨j, lt, rfl⟩
    have hl := Nat.mul_lt_mul_of_pos_left lt (period_pos hn a)
    rw [e] at hl
    exact ⟨hl, Nat.dvd_mul_right _ _⟩

/-- Injectivity of kernel indices. -/
theorem kernel_distinct (hn : 0 < n) (a j k : Nat)
    (h : period n a * j = period n a * k) : j = k :=
  Nat.mul_left_cancel (period_pos hn a) h

/-- Route existence from `n` down to `period n a`. -/
theorem period_route (hn : 0 < n) (a : Nat) : ∃ w, Route n (period n a) w :=
  reachable.mpr ⟨hn, period_pos hn a, by
    have e := Nat.dvd_mul_left (period n a) (Nat.gcd a n)
    rwa [← period_eq] at e⟩

/-- Quotient index `n / period n a = gcd(a, n)`. -/
theorem period_index (hn : 0 < n) (a : Nat) :
    n / period n a = Nat.gcd a n := by
  have e := Nat.mul_div_cancel (Nat.gcd a n) (period_pos hn a)
  rwa [← period_eq] at e

/-- Covering characterization of `period n a`. -/
theorem period_cover (hn : 0 < n) (a : Nat) :
    Cover n (period n a) ↔ Prime (Nat.gcd a n) := by
  have h := reachable.mp (period_route hn a)
  rw [cover_iff, period_index hn]
  exact ⟨fun t => t.2.2, fun hp => ⟨h.2.1, h.2.2, hp⟩⟩

/-- Multiplicity characterization of the route from `n` to `period n a`. -/
theorem period_rank (hn : 0 < n) (h : Route n (period n a) w)
    (hp : Prime p) (k : Nat) :
    k ≤ w.count p ↔ p ^ k ∣ n ∧ p ^ k ∣ a := by
  rw [← path_rank h hp, period_index hn]
  exact ⟨fun hd => ⟨Nat.dvd_trans hd (Nat.gcd_dvd_right _ _),
     Nat.dvd_trans hd (Nat.gcd_dvd_left _ _)⟩, fun h => Nat.dvd_gcd h.2 h.1⟩

/-- Every positive divisor `m ∣ n` is realized as `period n (n / m)`. -/
theorem every_destination (hn : 0 < n) (hm : 0 < m) (hd : m ∣ n) :
    period n (n / m) = m := by
  have hd' : n / m ∣ n := ⟨m, (Nat.div_mul_cancel hd).symm⟩
  have hp := Nat.div_pos (Nat.le_of_dvd hn hd) hm
  have he := period_eq n (n / m)
  rw [Nat.gcd_eq_left hd'] at he
  exact Nat.mul_left_cancel hp (he.symm.trans (Nat.div_mul_cancel hd).symm)

/-- A nontrivial return period is equivalent to a proper divisor `1 < gcd(a, n) < n`. -/
theorem splitting_shift (hn : 0 < n) (a : Nat) :
    1 < period n a ∧ period n a < n ↔ 1 < Nat.gcd a n ∧ Nat.gcd a n < n := by
  have gpos := Nat.gcd_pos_of_pos_right a hn
  have tpos := period_pos hn a
  have h : period n a < n ↔ 1 < Nat.gcd a n := by
    constructor
    · intro lt
      apply Nat.lt_of_mul_lt_mul_right (a := period n a)
      rwa [Nat.one_mul, ← period_eq]
    · intro lt
      have he := Nat.mul_lt_mul_of_pos_right lt tpos
      rwa [Nat.one_mul, ← period_eq] at he
  have k : Nat.gcd a n < n ↔ 1 < period n a := by
    constructor
    · intro lt
      apply Nat.lt_of_mul_lt_mul_left (a := Nat.gcd a n)
      rwa [Nat.mul_one, ← period_eq]
    · intro lt
      have he := Nat.mul_lt_mul_of_pos_left lt gpos
      rwa [Nat.mul_one, ← period_eq] at he
  rw [h, k, and_comm]

/-- Primality characterized by full-length additive orbits. -/
theorem prime_orbits (hn : 1 < n) :
    Prime n ↔ ∀ a : Nat, 0 < a → a < n → period n a = n := by
  have np : 0 < n := by omega
  constructor
  · intro hp a ap al
    have tl := Nat.le_of_dvd ap (Nat.gcd_dvd_left a n)
    rcases hp.2 (Nat.gcd a n) (Nat.gcd_dvd_right _ _) with h | h
    · rw [period, h, Nat.div_one]
    · omega
  · intro alln
    refine ⟨hn, ?_⟩
    intro d hd
    have dp := Nat.pos_of_dvd_of_pos hd np
    have dl := Nat.le_of_dvd np hd
    by_cases he : d = n
    · exact .inr he
    · have h := period_eq n d
      rw [alln d dp (by omega), Nat.gcd_eq_left hd] at h
      exact .inl (Nat.mul_right_cancel np (h.symm.trans (Nat.one_mul n).symm))

/-- Additive return congruence equivalence. -/
theorem add_return (a b n : Nat) : (a + b) % n = b % n ↔ n ∣ a := by
  constructor
  · intro h
    have h1 := Nat.mod_add_div (a + b) n
    rw [h] at h1
    have h2 := Nat.mod_add_div b n
    have e : a + n * (b / n) = n * ((a + b) / n) := by omega
    have hd : n ∣ (a + n * (b / n)) := by rw [e]; exact Nat.dvd_mul_right _ _
    have hsub := Nat.dvd_sub hd (Nat.dvd_mul_right n (b / n))
    simpa using hsub
  · intro hd
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]

/-- Meeting time equivalence for two additive orbits. -/
theorem meet_iff (hn : 0 < n) (hba : b ≤ a) (t : Nat) :
    a * t % n = b * t % n ↔ period n (a - b) ∣ t := by
  rw [← return_iff hn, ← add_return _ (b * t), Nat.mul_sub_right_distrib,
      Nat.sub_add_cancel (Nat.mul_le_mul_right t hba)]

/-- First meeting time of two additive orbits. -/
theorem first_meeting (hn : 0 < n) (hba : b ≤ a) :
    let r := period n (a - b)
    0 < r ∧ a * r % n = b * r % n ∧ ∀ t : Nat, 0 < t → a * t % n = b * t % n → r ≤ t :=
  ⟨period_pos hn _, (meet_iff hn hba _).mpr (Nat.dvd_refl _),
   fun t ht he => Nat.le_of_dvd ht ((meet_iff hn hba t).mp he)⟩

/-- Relative meeting witness on `N = 77`: individual periods are `77`, difference period is `11`. -/
theorem relative_example :
    period 77 1 = 77 ∧ period 77 2 = 77 ∧ period 77 8 = 77 ∧
    period 77 (2 - 1) = 77 ∧ period 77 (8 - 1) = 11 := by decide

/-- No decoder can recover `period 77 (a - b)` from `(period 77 a, period 77 b)` alone. -/
theorem no_separate_decoder :
    ¬ ∃ f : Nat → Nat → Nat, ∀ a b : Nat, 0 < b → b ≤ a → a < 77 →
      f (period 77 a) (period 77 b) = period 77 (a - b) := by
  rintro ⟨f, hf⟩
  have e := hf 2 1 (by decide) (by decide) (by decide)
  have d := hf 8 1 (by decide) (by decide) (by decide)
  change f 77 77 = 77 at e
  change f 77 77 = 11 at d
  omega

end TwoBeacons.Route
