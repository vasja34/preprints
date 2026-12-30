import Splitting.Barrier

namespace Splitting.Logic

variable {p q r s a b m n t x y z : Int} {k : Nat}

/-- A positive nonunit satisfying the prime product rule. -/
def BlockPrime (p : Int) : Prop := 1 < p ∧ primeProduct p

theorem small_not_divided (lo : 0 < a) (hi : a < p) : ¬ p ∣ a :=
  fun h => (Int.not_le.mpr hi) (Int.le_of_dvd lo h)

theorem prime_coprime (hp : primeProduct p) (pn : p ≠ 0)
    (na : ¬ p ∣ a) : p.gcd a = 1 := by
  obtain ⟨z, hz⟩ := Int.gcd_dvd_left p a
  have h1 := hp _ _ (show p ∣ (↑(p.gcd a) : Int)*z by rw [← hz]; exact Int.dvd_refl _)
  have h2 := h1.resolve_left (fun h => na (Int.dvd_trans h (Int.gcd_dvd_right p a)))
  obtain ⟨v, hv⟩ := h2
  have one : (↑(p.gcd a) : Int)*v = 1 := by
    apply Int.eq_of_mul_eq_mul_left pn
    rw [Int.mul_one]
    exact (show p * (↑(p.gcd a)*v) = ↑(p.gcd a)*(p*v) by ac_rfl).trans
      ((congrArg (fun w : Int => ↑(p.gcd a)*w) hv.symm).trans hz.symm)
  have le := Int.le_of_dvd (by decide : (0 : Int) < 1)
    (show (↑(p.gcd a) : Int) ∣ 1 from ⟨v, one.symm⟩)
  have pos := Int.gcd_pos_of_ne_zero_left a pn
  omega

theorem coprime_linear (h : a.gcd b = 1) : ∃ u v : Int, a*u + b*v = 1 := by
  have be := Nat.extendedGcd_bezout a.natAbs b.natAbs
  rw [← Int.gcd_eq_natAbs_gcd_natAbs, h] at be
  let E := a.natAbs.extendedGcd b.natAbs
  change (1:Int) = ↑a.natAbs * E.coeffA + ↑b.natAbs * E.coeffB at be
  obtain ⟨u, hu⟩ := (Int.dvd_natAbs.mpr (Int.dvd_refl a))
  obtain ⟨v, hv⟩ := (Int.dvd_natAbs.mpr (Int.dvd_refl b))
  rw [hu, hv, Int.mul_assoc, Int.mul_assoc b] at be
  exact ⟨_, _, be.symm⟩

theorem coprime_merge (h : a.gcd b = 1) (u v : Int) :
    ∃ z : Int, z%a = u%a ∧ z%b = v%b := by
  obtain ⟨r, s, eq⟩ := coprime_linear h
  refine ⟨b*s*u+a*r*v, ?_, ?_⟩
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨r*(v-u), ?_⟩
    calc
      _ = b*s*u+a*r*v-(a*r+b*s)*u := by rw [eq, Int.one_mul]
      _ = _ := by grind
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨s*(u-v), ?_⟩
    calc
      _ = b*s*u+a*r*v-(a*r+b*s)*v := by rw [eq, Int.one_mul]
      _ = _ := by grind

theorem coprime_supply (h : a.gcd b = 1) (ht : a ∣ t) (hu : b ∣ t) : a*b ∣ t := by
  obtain ⟨r, s, eq⟩ := coprime_linear h
  obtain ⟨x, hx⟩ := ht
  obtain ⟨y, hy⟩ := hu
  refine ⟨r*y+s*x, ?_⟩
  calc
    t = (a*r+b*s)*t := by rw [eq, Int.one_mul]
    _ = a*r*(b*y)+b*s*(a*x) := by rw [Int.add_mul, ← hx, ← hy]
    _ = _ := by grind

theorem prime_power_coprime (hp : BlockPrime p) (na : ¬ p ∣ a) (k : Nat) :
    (p^k).gcd a = 1 := by
  have h : p.natAbs.Coprime a.natAbs := prime_coprime hp.2 (by have := hp.1; omega) na
  rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow]
  exact (h.pow_left k).gcd_eq_one

theorem prime_distinct (hp : BlockPrime p) (hq : BlockPrime q) (hne : p ≠ q) :
    ¬ p ∣ q := by
  intro bad
  obtain ⟨z, hz⟩ := bad
  have h : q ∣ p*z := by rw [← hz]; exact Int.dvd_refl _
  rcases hq.2 p z h with h1|h2
  · exact hne (Int.dvd_antisymm (by have := hp.1; omega) (by have := hq.1; omega)
      ⟨z, hz⟩ h1)
  · obtain ⟨u, hu⟩ := h2
    have qn : q ≠ 0 := by have := hq.1; omega
    have e : 1 = p*u := by
      apply Int.eq_of_mul_eq_mul_left qn
      rw [Int.mul_one, show q*(p*u) = p*(q*u) by ac_rfl, ← hu]
      exact hz
    exact small_not_divided (by decide) hp.1 ⟨u, e⟩

theorem prime_in_run (m : Nat) (lo : 1 < m) :
    ∃ q : Int, BlockPrime q ∧ q ∣ (m:Int) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases good : primeProduct (m:Int)
    · exact ⟨m, ⟨by omega, good⟩, Int.dvd_refl _⟩
    apply Classical.byContradiction
    intro none
    apply good
    intro a b prod
    by_cases ma : (m:Int) ∣ a
    · exact .inl ma
    right
    have cp : (m:Int).gcd a = 1 := by
      have pos := Int.gcd_pos_of_ne_zero_left a (show (m:Int) ≠ 0 by omega)
      have le := Int.gcd_le_left a (show 0 < (m:Int) by omega)
      have ne : (↑((m:Int).gcd a) : Int) ≠ (m:Int) := by
        intro eq
        have h := Int.gcd_dvd_right (m:Int) a
        rw [eq] at h
        exact ma h
      by_cases more : 1 < (m:Int).gcd a
      · obtain ⟨q, hq, dvd⟩ := ih ((m:Int).gcd a) (by omega) more
        exact False.elim (none ⟨q, hq, Int.dvd_trans dvd (Int.gcd_dvd_left _ _)⟩)
      · omega
    obtain ⟨i, j, eq⟩ := coprime_linear cp
    obtain ⟨w, ew⟩ := prod
    refine ⟨i*b+j*w, ?_⟩
    calc
      b = (↑m*i+a*j)*b := by rw [eq, Int.one_mul]
      _ = ↑m*i*b+j*(a*b) := by grind
      _ = _ := by rw [ew]; grind

/-- Pull a complete power out of a positive tally, leaving a strictly smaller tail. -/
theorem separate_power (hp : BlockPrime p) (m : Nat) (hm : 0 < m) (hit : p ∣ (m:Int)) :
    ∃ k n : Nat, k ≠ 0 ∧ 0 < n ∧ n < m ∧ ¬ p ∣ (n:Int) ∧ (m:Int) = p^k*n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨t, ht⟩ := hit
    have pos : 0 < p*t := by rw [← ht]; omega
    have posT := Int.pos_of_mul_pos_right pos (by have := hp.1; omega)
    have lt := Int.mul_lt_mul_of_pos_right hp.1 posT
    rw [Int.one_mul, ← ht] at lt
    let b := t.toNat
    have eb : (b:Int) = t := by unfold b; omega
    have bm : b < m := by omega
    have bz : 0 < b := by omega
    by_cases next : p ∣ (b:Int)
    · obtain ⟨k, n, _, nz, nb, miss, eq⟩ := ih b bm bz next
      refine ⟨k+1, n, by omega, nz, Nat.lt_trans nb bm, miss, ?_⟩
      rw [ht, ← eb, eq, Int.pow_succ]
      ac_rfl
    · exact ⟨1, b, by decide, bz, bm, next, by rw [Int.pow_one, eb]; exact ht⟩

theorem positive_blocks (m : Nat) (hm : 0 < m) :
    ∃ L : List (Int × Nat), (∀ pair ∈ L, BlockPrime pair.1 ∧ pair.2 ≠ 0) ∧
      ∀ d : Int, (m:Int) ∣ d ↔ ∀ pair ∈ L, pair.1 ^ pair.2 ∣ d := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases init : m = 1
    · refine ⟨[], by simp, fun d => ⟨fun _ => by simp, fun _ => ?_⟩⟩
      rw [init]
      exact Int.one_dvd _
    obtain ⟨q, hq, dv⟩ := prime_in_run m (by omega)
    obtain ⟨k, n, nk, nz, lt, miss, eq⟩ := separate_power hq m hm dv
    obtain ⟨L, good, reaches⟩ := ih n lt nz
    have cp := prime_power_coprime hq miss k
    refine ⟨(q,k) :: L, ?_, ?_⟩
    · intro pair atPair
      rcases List.mem_cons.mp atPair with rfl|tail
      · exact ⟨hq,nk⟩
      · exact good pair tail
    · intro d
      rw [eq]
      constructor
      · intro h pair atPair
        rcases List.mem_cons.mp atPair with rfl|tail
        · exact Int.dvd_trans (Int.dvd_mul_right ..) h
        · exact (reaches d).mp (Int.dvd_trans (Int.dvd_mul_left ..) h) pair tail
      · intro all
        exact coprime_supply cp (all (q,k) (List.mem_cons_self ..))
          ((reaches d).mpr (fun pair hp => all pair (List.mem_cons_of_mem _ hp)))

theorem complete_blocks {h : Int} (hn : h ≠ 0) :
    ∃ L : List (Int × Nat), (∀ pair ∈ L, BlockPrime pair.1 ∧ pair.2 ≠ 0) ∧
      ∀ d : Int, h ∣ d ↔ ∀ pair ∈ L, pair.1 ^ pair.2 ∣ d := by
  obtain ⟨L, good, reaches⟩ := positive_blocks h.natAbs (Int.natAbs_pos.mpr hn)
  exact ⟨L, good, fun d => Int.natAbs_dvd.symm.trans (reaches d)⟩

theorem barrier_replace (same : x%m = y%m) (hy : m ∣ barrierValue p r s y) :
    m ∣ barrierValue p r s x := by
  rw [Int.dvd_iff_emod_eq_zero, barrier_mod, same, ← barrier_mod]
  exact Int.emod_eq_zero_of_dvd hy

def outsidePowers (p r s : Int) : Prop :=
  ∀ q : Int, BlockPrime q → q ≠ p → ∀ k : Nat, k ≠ 0 →
    ∃ u : Int, q^k ∣ barrierValue p r s u

theorem combine_powers (off : outsidePowers p r s) (m : Nat)
    (hm : 0 < m) (away : ¬ p ∣ (m:Int)) : ∃ t : Int, (m:Int) ∣ barrierValue p r s t := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases init : m = 1
    · exact ⟨0, by rw [init]; exact Int.one_dvd _⟩
    obtain ⟨q, hq, dv⟩ := prime_in_run m (by omega)
    have ne : q ≠ p := fun e => away (e ▸ dv)
    obtain ⟨k, n, nk, nz, lt, miss, eq⟩ := separate_power hq m hm dv
    have ns : ¬ p ∣ (n:Int) := by
      intro h
      apply away
      rw [eq]
      exact Int.dvd_mul_of_dvd_right h
    obtain ⟨u, hu⟩ := off q hq ne k nk
    obtain ⟨v, hv⟩ := ih n lt nz ns
    have cp := prime_power_coprime hq miss k
    obtain ⟨t, tu, tv⟩ := coprime_merge cp u v
    rw [eq]
    exact ⟨t, coprime_supply cp (barrier_replace tu hu) (barrier_replace tv hv)⟩

theorem complete_roots (hp : BlockPrime p) (off : outsidePowers p r s) :
    barrierRoots p r s := by
  intro m away
  have nz : m ≠ 0 := fun h => away (by rw [h]; exact Int.dvd_zero _)
  obtain ⟨v, hv⟩ := combine_powers off m.natAbs (Int.natAbs_pos.mpr nz)
    (fun h => away (Int.dvd_natAbs.mp h))
  have cp := prime_power_coprime hp away 3
  obtain ⟨t, tu, tv⟩ := coprime_merge cp 0 v
  refine ⟨t, coprime_supply cp (barrier_replace tu ?_) (barrier_replace tv (Int.natAbs_dvd.mp hv))⟩
  have dz := barrier_multiple p r s 0
  rw [Int.mul_zero] at dz
  rw [dz]
  exact Int.dvd_mul_right ..

/-- Equality of remainders expressed in the divisibility notation. -/
theorem same_residue : a%p = b%p ↔ p ∣ a-b :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

theorem odd_prime (hp : BlockPrime p) (ne : p ≠ 2) : p%2 = 1 := by
  have n := prime_distinct (show BlockPrime 2 from ⟨by decide, barrier_prime_two⟩) hp
    (Ne.symm ne)
  rw [Int.dvd_iff_emod_eq_zero] at n
  omega

def halfSize (p : Int) : Nat := ((p-1)/2).toNat

def squareList (p a : Int) : List Int :=
  (List.range (halfSize p)).map (fun i => a*(↑i+1)^2%p)

theorem square_length (p a : Int) : (squareList p a).length = halfSize p := by
  rw [squareList, List.length_map, List.length_range]

theorem square_member (mem : z ∈ squareList p a) :
    ∃ i : Int, 0 < i ∧ 2*i < p ∧ a*i^2%p = z := by
  obtain ⟨j, mj, eq⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp mj
  unfold halfSize at lt
  exact ⟨↑j+1, by omega, by omega, eq⟩

theorem square_injects (hp : BlockPrime p) (na : ¬ p ∣ a)
    (lo : 0 < x) (hi : 2*x < p) (lo' : 0 < y) (hi' : 2*y < p)
    (eq : a*x^2%p = a*y^2%p) : x = y := by
  have dv := same_residue.mp eq
  rw [show a*x^2 - a*y^2 = a*((x+y)*(x-y)) by grind] at dv
  have d := (hp.2 _ _ ((hp.2 _ _ dv).resolve_left na)).resolve_left
    (small_not_divided (by omega) (by omega))
  by_cases e : 0 < x-y
  · have h0 := Int.le_of_dvd e d
    omega
  by_cases f : x = y
  · exact f
  have h0 := Int.le_of_dvd (show 0 < -(x-y) by omega) (Int.dvd_neg.mpr d)
  omega

theorem square_distinct (hp : BlockPrime p) (na : ¬ p ∣ a) : (squareList p a).Nodup := by
  rw [squareList, List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j mi mj ne eq
  have lt := List.mem_range.mp mi
  have lt' := List.mem_range.mp mj
  unfold halfSize at lt lt'
  have same := square_injects hp na (x := ↑i+1) (y := ↑j+1)
    (by omega) (by omega) (by omega) (by omega) eq
  omega

theorem square_nonzero (hp : BlockPrime p) (na : ¬ p ∣ a) :
    ¬ (0:Int) ∈ squareList p a := by
  intro mem
  obtain ⟨i, lo, hi, eq⟩ := square_member mem
  have dv := Int.dvd_of_emod_eq_zero eq
  exact small_not_divided lo (by omega) (prime_power_base hp.2 (by decide)
    ((hp.2 _ _ dv).resolve_left na))

theorem square_residue (hp : BlockPrime p) (mem : z ∈ squareList p a) :
    0 ≤ z ∧ z < p := by
  obtain ⟨i, _, _, rfl⟩ := square_member mem
  have h := hp.1
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem square_divide (hp : BlockPrime p) (ni : ¬ p ∣ y) (eq : x^2%p = a*y^2%p) :
    ∃ t : Int, p ∣ t^2-a := by
  have hn : p ≠ 0 := by have := hp.1; omega
  obtain ⟨r, s, be⟩ := coprime_linear (prime_coprime hp.2 hn ni)
  obtain ⟨k, dv⟩ := same_residue.mp eq
  refine ⟨x*s, k*s^2-a*r*(y*s+1), ?_⟩
  calc
    (x*s)^2-a = (x^2-a*y^2)*s^2 + a*(y*s-1)*(y*s+1) := by grind
    _ = p*k*s^2 + a*(-(p*r))*(y*s+1) := by rw [dv, show y*s-1 = -(p*r) by omega]
    _ = _ := by grind

theorem square_separate (hp : BlockPrime p) (na : avoidsSquares p a)
    (mem : x ∈ squareList p 1) (mem' : y ∈ squareList p a) : x ≠ y := by
  obtain ⟨i, _, _, rfl⟩ := square_member mem
  obtain ⟨j, lj, uj, rfl⟩ := square_member mem'
  intro eq
  rw [Int.one_mul] at eq
  obtain ⟨t, dv⟩ := square_divide hp (small_not_divided lj (by omega)) eq
  exact na t dv

def residueList (p : Int) : List Int :=
  (List.range p.toNat).map (fun i : Nat => (i:Int))

theorem residue_member (range : 0 ≤ z ∧ z < p) : z ∈ residueList p :=
  List.mem_map.mpr ⟨z.toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg range.1⟩

theorem residue_distinct (p : Int) : (residueList p).Nodup := by
  rw [residueList, List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro i j ne eq
  exact ne (Int.ofNat_inj.mp eq)

theorem square_exhaustion (hp : BlockPrime p) (ne : p ≠ 2) (na : avoidsSquares p a)
    (nb : ¬ p ∣ b) : b%p ∈ squareList p 1 ++ squareList p a := by
  apply Classical.byContradiction
  intro none
  have h := hp.1
  have no : ¬ p ∣ 1 := small_not_divided (by decide) h
  let L := squareList p 1 ++ squareList p a
  have dup : L.Nodup := List.nodup_append.mpr
    ⟨square_distinct hp no, square_distinct hp (avoids_zero na),
      fun _ hx _ hy => square_separate hp na hx hy⟩
  have miss : ¬ (0:Int) ∈ L := by
    intro z
    exact (List.mem_append.mp z).elim (square_nonzero hp no) (square_nonzero hp (avoids_zero na))
  have all : (0 :: b%p :: L).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, none, dup⟩
    intro z
    rcases List.mem_cons.mp z with eq|mem
    · exact nb (Int.dvd_of_emod_eq_zero eq.symm)
    · exact miss mem
  have subset : 0 :: b%p :: L ⊆ residueList p := by
    intro z mem
    apply residue_member
    rcases List.mem_cons.mp mem with rfl|tail
    · omega
    rcases List.mem_cons.mp tail with rfl|tail
    · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    exact (List.mem_append.mp tail).elim (square_residue hp) (square_residue hp)
  have le := all.length_le_of_subset subset
  simp only [List.length_cons, L, List.length_append, square_length, residueList,
    List.length_map, List.length_range, halfSize] at le
  have := odd_prime hp ne
  omega

def HasSquare (q a : Int) : Prop := ∃ t : Int, q ∣ t^2-a

theorem square_triple (hp : BlockPrime p) (ne : p ≠ 2) (nb : ¬ p ∣ b) (a : Int) :
    HasSquare p a ∨ HasSquare p b ∨ HasSquare p (a*b) := by
  by_cases yes : HasSquare p a
  · exact .inl yes
  have na : avoidsSquares p a := fun t h => yes ⟨t, h⟩
  rcases List.mem_append.mp (square_exhaustion hp ne na nb) with mem|mem
  · obtain ⟨i, _, _, eq⟩ := square_member mem
    rw [Int.one_mul] at eq
    exact .inr (.inl ⟨i, same_residue.mp eq⟩)
  · obtain ⟨i, _, _, eq⟩ := square_member mem
    have dv := Int.dvd_mul_of_dvd_right (b := a) (same_residue.mp eq)
    rw [show a * (a*i^2-b) = (a*i)^2 - a*b by grind] at dv
    exact .inr (.inr ⟨a*i, dv⟩)

theorem half_member (lo : 0 < x) (hi : 2*x < p) : x^2%p ∈ squareList p 1 := by
  apply List.mem_map.mpr
  refine ⟨x.toNat-1, List.mem_range.mpr (by unfold halfSize; omega), ?_⟩
  rw [show (↑(x.toNat-1) : Int)+1 = x by omega, Int.one_mul]

theorem square_small (hp : BlockPrime p) (ne : p ≠ 2) (hs : HasSquare p z) :
    z%p ∈ (0 :: squareList p 1) := by
  obtain ⟨t, dv⟩ := hs
  rw [← same_residue] at dv
  rw [← dv]
  have mod : t^2%p = (t%p)^2%p := by
    rw [show t^2 = t*t by grind, show (t%p)^2 = (t%p)*(t%p) by grind]
    exact Int.mul_emod ..
  rw [mod]
  have h := hp.1
  have lo := Int.emod_nonneg t (show p ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos t (show 0 < p by omega)
  by_cases zero : t%p = 0
  · rw [zero]
    simp
  apply List.mem_cons_of_mem
  by_cases small : 2*(t%p) < p
  · exact half_member (by omega) small
  have eq : (t%p)^2%p = (p-t%p)^2%p := by
    apply same_residue.mpr
    exact ⟨2*(t%p)-p, by grind⟩
  rw [eq]
  have odd := odd_prime hp ne
  exact half_member (by omega) (by omega)

theorem missing_square (hp : BlockPrime p) (ne : p ≠ 2) : ∃ a : Int, avoidsSquares p a := by
  apply Classical.byContradiction
  intro all
  have sub : residueList p ⊆ 0 :: squareList p 1 := by
    intro z hz
    obtain ⟨i, mi, rfl⟩ := List.mem_map.mp hz
    have lt := List.mem_range.mp mi
    have hs : HasSquare p ↑i := by
      apply Classical.byContradiction
      exact fun miss => all ⟨i, fun t h => miss ⟨t,h⟩⟩
    have present := square_small hp ne hs
    rw [Int.emod_eq_of_lt (by omega) (by omega : (i:Int) < p)] at present
    exact present
  have le := (residue_distinct p).length_le_of_subset sub
  simp only [List.length_cons, square_length, residueList, List.length_map, List.length_range,
    halfSize] at le
  have := hp.1
  omega

theorem move_nonsquare (h : avoidsSquares p a) (e : b%p = a%p) : avoidsSquares p b := by
  intro t ht
  apply h t
  exact same_residue.mp ((same_residue.mpr ht).trans e)

theorem congruence_odd_step (hp : BlockPrime p) (ne : p ≠ 2)
    (ha : ¬ p ∣ a) (hk : k ≠ 0) (he : p^k ∣ t^2-a) : HasSquare (p^(k+1)) a := by
  have hn : p ≠ 0 := by have := hp.1; omega
  have base : p ∣ p^k := by
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ l => rw [Int.pow_succ]; exact Int.dvd_mul_left ..
  have nt : ¬ p ∣ t := by
    intro h
    have sq : p ∣ t^2 := by rw [show t^2=t*t by grind]; exact Int.dvd_mul_of_dvd_left h
    exact prime_difference sq ha (Int.dvd_trans base he)
  have n : ¬ p ∣ 2*t := prime_avoids hp.2 (small_not_divided (by decide)
    (by have := hp.1; omega)) nt
  obtain ⟨r, s, lin⟩ := coprime_linear (prime_coprime hp.2 hn n)
  obtain ⟨z, hz⟩ := he
  obtain ⟨u, hu⟩ := base
  refine ⟨t-p^k*s*z, ?_⟩
  rw [Int.pow_succ]
  refine ⟨r*z+u*(s*z)^2, ?_⟩
  calc
    _ = (t^2-a) - p^k * (2*t*s*z) + p^k * (p^k * (s*z)^2) := by grind
    _ = p^k * ((1-2*t*s)*z + p^k*(s*z)^2) := by rw [hz]; grind
    _ = _ := by rw [show 1-2*t*s = p*r by omega, hu]; grind

theorem lift_odd_square (hp : BlockPrime p) (ne : p ≠ 2)
    (ha : ¬ p ∣ a) (hs : HasSquare p a) (hk : k ≠ 0) : HasSquare (p^k) a := by
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ n =>
    clear hk
    induction n with
    | zero => rw [Int.pow_one]; exact hs
    | succ j ih =>
      obtain ⟨t, ht⟩ := ih
      exact congruence_odd_step hp ne ha (by omega) ht

theorem odd_triple_power (hp : BlockPrime p) (ne : p ≠ 2) (na : ¬ p ∣ a)
    (nb : ¬ p ∣ b) (hk : k ≠ 0) :
    HasSquare (p^k) a ∨ HasSquare (p^k) b ∨ HasSquare (p^k) (a*b) := by
  rcases square_triple hp ne nb a with h|h|h
  · exact .inl (lift_odd_square hp ne na h hk)
  · exact .inr (.inl (lift_odd_square hp ne nb h hk))
  · exact .inr (.inr (lift_odd_square hp ne (prime_avoids hp.2 na nb) h hk))

theorem binary_lift (ha : 8 ∣ a-1) (k : Nat) :
    ∃ u : Int, (2:Int)^(k+3) ∣ (2*u+1)^2-a := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [show (2:Int)^(0+3) = 8 by decide, show (2*(0:Int)+1)^2-a = -(a-1) by grind]
    exact Int.dvd_neg.mpr ha
  | succ k ih =>
    obtain ⟨u,z,hz⟩ := ih
    let w : Int := 2^k
    have c : (2:Int)^(k+3) = 8*w := by
      unfold w
      rw [Int.pow_add]
      grind
    have c' : (2:Int)^(k.succ+3) = 16*w := by
      rw [show k.succ+3 = k+3+1 by omega, Int.pow_succ, c]
      grind
    rw [c] at hz
    rw [c']
    refine ⟨u + 2*w*z, z*(u+1+w*z), ?_⟩
    calc
      _ = ((2*u+1)^2-a) + 8*w*z*(2*u+1) + 16*w*w*z*z := by grind
      _ = _ := by rw [hz]; grind

theorem binary_power (ha : 8 ∣ a-1) (k : Nat) : HasSquare ((2:Int)^k) a := by
  obtain ⟨u, h⟩ := binary_lift ha k
  rw [Int.pow_add] at h
  exact ⟨2*u+1, Int.dvd_trans (Int.dvd_mul_right ..) h⟩

theorem barrier_factor (hit : HasSquare m p ∨ HasSquare m r ∨ HasSquare m (p*r) ∨
    HasSquare m s ∨ HasSquare m (p*s)) :
    ∃ t : Int, m ∣ barrierValue p r s t := by
  unfold barrierValue barrierForm
  simp only [Int.one_pow, Int.mul_one]
  rcases hit with ⟨t,h⟩|⟨t,h⟩|⟨t,h⟩|⟨t,h⟩|⟨t,h⟩
  · exact ⟨t, Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left h)))⟩
  · exact ⟨t, Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right h)))⟩
  · exact ⟨t, Int.dvd_mul_of_dvd_left
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right h))⟩
  · exact ⟨t, Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right h)⟩
  · exact ⟨t, Int.dvd_mul_of_dvd_right h⟩

theorem outside_odd (hp : BlockPrime p) (hq : BlockPrime q) (ne : q ≠ p)
    (odd : q ≠ 2) (aux : ¬ q ∣ r ∨ ¬ q ∣ s) (hk : k ≠ 0) :
    ∃ t : Int, q^k ∣ barrierValue p r s t := by
  have no := prime_distinct hq hp ne
  apply barrier_factor
  rcases aux with nr|ns
  · rcases odd_triple_power hq odd no nr hk with hit|hit|hit
    · exact .inl hit
    · exact .inr (.inl hit)
    · exact .inr (.inr (.inl hit))
  · rcases odd_triple_power hq odd no ns hk with hit|hit|hit
    · exact .inl hit
    · exact .inr (.inr (.inr (.inl hit)))
    · exact .inr (.inr (.inr (.inr hit)))

theorem prime_two_block : BlockPrime 2 := ⟨by decide, barrier_prime_two⟩

theorem two_roots : barrierRoots 2 3 5 := by
  apply complete_roots prime_two_block
  intro q hq ne k hk
  apply outside_odd prime_two_block hq ne ne _ hk
  by_cases hit : q ∣ 3
  · right
    intro bad
    exact prime_distinct hq prime_two_block ne (Int.dvd_sub bad hit)
  · exact .inl hit

theorem odd_roots (hp : BlockPrime p) (h8 : (8:Int) ∣ r-1) :
    barrierRoots p r (r+p) := by
  apply complete_roots hp
  intro q hq ne k hk
  by_cases even : q = 2
  · rw [even]
    exact barrier_factor (.inr (.inl (binary_power h8 k)))
  apply outside_odd hp hq ne even _ hk
  by_cases hit : q ∣ r
  · right
    intro bad
    have dv := Int.dvd_sub bad hit
    rw [show r+p-r = p by omega] at dv
    exact prime_distinct hq hp ne dv
  · exact .inl hit

theorem reduce_congruence (d : p ∣ m) (t : Int) : t%m%p = t%p := by
  have eq := Int.emod_add_mul_ediv t m
  apply same_residue.mpr
  rw [show t%m - t = -(m*(t/m)) by omega]
  exact Int.dvd_neg.mpr (Int.dvd_mul_of_dvd_left d)

theorem odd_parameters (hp : BlockPrime p) (ne : p ≠ 2) :
    ∃ r : Int, 0 < r ∧ 8 ∣ r-1 ∧ avoidsSquares p r ∧ avoidsSquares p (r+p) := by
  obtain ⟨a, na⟩ := missing_square hp ne
  have cp : (8:Int).gcd p = 1 := prime_power_coprime prime_two_block
    (prime_distinct prime_two_block hp (Ne.symm ne)) 3
  obtain ⟨t, t8, tp⟩ := coprime_merge cp 1 a
  let r := t % (8*p)
  have nr : avoidsSquares p r :=
    move_nonsquare na ((reduce_congruence (Int.dvd_mul_left ..) t).trans tp)
  have eq8 : r%8 = 1%8 := (reduce_congruence (Int.dvd_mul_right ..) t).trans t8
  have pos := hp.1
  have rz : 0 ≤ r := Int.emod_nonneg t (by omega)
  have next : (r+p)%p = r%p := by
    rw [same_residue, show r+p-r = p by omega]
    exact Int.dvd_refl _
  exact ⟨r, by omega, same_residue.mp eq8, nr, move_nonsquare nr next⟩

/-- Every power of every positive prime has a two-variable test on signed
    counts. There are no residual root, primality-lifting or cap hypotheses. -/
theorem prime_power_tests {p : Int} (hp : BlockPrime p) :
    ∃ r s : Int, 0 < r ∧ 0 < s ∧ ∀ k : Nat, k ≠ 0 → ∀ d : Int,
      barrierTest p r s k d ↔ ¬ p^k ∣ d := by
  by_cases even : p = 2
  · rw [even]
    exact ⟨3, 5, by decide, by decide, fun _ hk _ => barrier_two_iff hk two_roots⟩
  obtain ⟨r, rz, h8, nr, ns⟩ := odd_parameters hp even
  have pos := hp.1
  have pn : p ≠ 0 := by omega
  have cap := barrier_cap_nonsquare hp.2 pn (small_not_divided (by decide) pos) nr ns
  exact ⟨r, r+p, rz, by omega, fun _ hk _ => barrier_local_iff hp.2 pn hk cap (odd_roots hp h8)⟩

end Splitting.Logic
