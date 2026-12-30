import SplitArithmetic.PrimeList

/-! Each entry has its own rival. On a run with a cyclic input the
rival is silent except at that one residue and that one modulus. -/
namespace SplitArithmetic.Cost

def candidate (D : Data) (b r : ℤ) : Op :=
  ⟨D.t-r,b,-(poly D.t D.n r / b),r⟩

def base (D : Data) := candidate D 1 D.s

variable {D : Data} {H p : ℕ} {r k z : ℤ} {T U : Op}

theorem candidate_valid {b : ℤ} (u : b ≠ 0) (a : D.m ∣ r-D.s)
    (h : D.m*b ∣ poly D.t D.n r) : admits D (candidate D b r) := by
  obtain ⟨y,g⟩ := h
  have j : poly D.t D.n r/b = D.m*y := by
    rw [g, mul_comm D.m, mul_assoc,Int.mul_ediv_cancel_left _ u]
  have t : poly D.t D.n r = D.m*b*y := g
  unfold poly at t
  refine ⟨?_,⟨by simp [candidate,trace],?_⟩,a⟩
  · change D.m ∣ -(poly D.t D.n r/b)
    rw [j];exact dvd_neg.mpr (dvd_mul_right _ _)
  simp only [det,candidate,j]
  linear_combination -t

theorem starting (D : Data) : admits D (base D) ∧ reachAll (base D) up := by
  have v : D.m*1 ∣ poly D.t D.n D.s := by simpa using D.root
  exact ⟨candidate_valid one_ne_zero (by simp) v,(at_unit _).mpr (by simp [base,candidate])⟩

theorem alternative (g : (p,r) ∈ pool D H) :
    promise D H (candidate D p r) ∧ ¬reachAll (candidate D p r) up := by
  obtain ⟨a,h,_,_,z,t⟩ := listed.mp g
  have k := a.one_lt
  refine ⟨⟨candidate_valid (by omega) z t,?_⟩,?_⟩
  · simpa [candidate] using h
  rw [at_unit]
  simp [candidate,abs_of_nonneg]
  omega

theorem one (a : admits D T) : shifted D.m T z 1 ↔ D.m ∣ D.s-z := by
  rw [shift_arithmetic, mul_one,and_iff_right (one_dvd _)]
  have e : T.d-z = (T.d-D.s)+(D.s-z) := by ring
  rw [e,dvd_add_right a.2.2]

theorem silent {b : ℤ} (hb : b = 1 ∨ b = -1) (g : 0 < k) (e : k ≠ 1) : ¬k ∣ b := by
  intro t
  have v := (dvd_abs _ _).mpr t
  rw [show |b| = 1 by rcases hb with rfl|rfl <;> decide] at v
  exact e (le_antisymm (Int.le_of_dvd one_pos v) g)

theorem common (a : admits D T) (b : admits D U) : readings T = readings U :=
  (same_readings _ _).mpr ⟨a.2.1.1.trans b.2.1.1.symm,a.2.1.2.trans b.2.1.2.symm⟩

def key (m : ℤ) : Ask → Option Key
  | .measure _ _ => none
  | .test x l _ => some (l.toNat, x % (m*l))

theorem unique_reply (a : admits D T) (w : reachAll T up) (g : (p,r) ∈ pool D H)
    (j : Ask) (u : reply D.m T j ≠ reply D.m (candidate D p r) j) :
    key D.m j = some (p,r) := by
  have c := (alternative g).1.1
  cases j with
  | measure x y =>
    exact (u (congrFun (congrFun (common a c) x) y)).elim
  | test x l t =>
    by_cases h : l = 1
    · subst l
      simp only [reply] at u
      have k := (one (z:=x) a).trans (one c).symm
      exfalso
      apply u
      split <;> split <;> tauto
    have d : ¬ shifted D.m T x l := fun y =>
      silent ((abs_eq (by decide : (0:ℤ) ≤ 1)).mp ((at_unit _).mp w)) t h
        ((shift_arithmetic _ _ _ _).mp y).1
    have e : shifted D.m (candidate D p r) x l := by
      by_contra f
      simp [reply,d,f] at u
    obtain ⟨i,o⟩ := (shift_arithmetic _ _ _ _).mp e
    change l ∣ (p:ℤ) at i
    have b : l.toNat ∣ p := Int.natCast_dvd_natCast.mp (by
      rw [Int.toNat_of_nonneg t.le];exact i)
    obtain ⟨p₁,_,pr,rs,_⟩ := listed.mp g
    have eq := (Nat.dvd_prime p₁).mp b |>.resolve_left (by omega)
    have q : l = p := by omega
    change D.m*l ∣ r-x at o
    have s : x % (D.m*l) = r % (D.m*l) := Int.modEq_iff_dvd.mpr o
    rw [q] at s
    change some (l.toNat,x%(D.m*l)) = _
    rw [q,s,Int.emod_eq_of_lt pr rs,Int.toNat_natCast]

end SplitArithmetic.Cost
