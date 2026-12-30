import SplitArithmetic.Decision

/-! Keeping all public data except H fixed, every finite cyclic run can
be imitated by a noncyclic alternative. No distributional assumption. -/
namespace SplitArithmetic.Cost

def decides (D : Data) (P : Program) :=
  ∀ T, admits D T →
    (∃ L b, Run D.m T P [] L b) ∧
    ∀ L b, Run D.m T P [] L b → (b = true ↔ reachAll T up)

def avoid (D : Data) (l : ℤ) :=
  1 + l * (2*D.s-D.t + poly D.t D.n D.s * l)

def far (D : Data) (l : ℤ) :=
  candidate D (avoid D l) (D.s + poly D.t D.n D.s*l)

theorem enough (D : Data) {l : ℤ} (h : |2*D.s-D.t| < l) : 1 < avoid D l := by
  have z := positive_residual D.definite D.s
  have p : 0 < l := lt_of_le_of_lt (abs_nonneg _) h
  have g : 0 < 2*D.s-D.t + poly D.t D.n D.s*l := by
    have := le_mul_of_one_le_left p.le (show 1 ≤ poly D.t D.n D.s from z)
    have := neg_le_abs (2*D.s-D.t)
    omega
  exact lt_add_of_pos_right _ (mul_pos p g)

theorem distant (D : Data) {l : ℤ} (h : |2*D.s-D.t| < l) :
    admits D (far D l) ∧ ¬reachAll (far D l) up := by
  have a := enough D h
  constructor
  · apply candidate_valid (by omega : avoid D l ≠ 0)
    · rw [add_sub_cancel_left];exact dvd_mul_of_dvd_left D.root _
    have e : poly D.t D.n (D.s+poly D.t D.n D.s*l) = poly D.t D.n D.s * avoid D l := by
      unfold avoid poly
      ring
    rw [e]
    exact mul_dvd_mul D.root (dvd_refl _)
  rw [at_unit]
  change |avoid D l| ≠ 1
  rw [abs_of_pos (by omega : 0 < avoid D l)]
  omega

theorem outside (D : Data) {l : ℤ} (h : |2*D.s-D.t| < l)
    (j : Ask) (g : modulus j ∣ l) :
    reply D.m (base D) j = reply D.m (far D l) j := by
  have a := (starting D).1
  have b := (distant D h).1
  cases j with
  | measure r s => exact congrFun (congrFun (common a b) r) s
  | test x k p =>
    have e : shifted D.m (base D) x k ↔ shifted D.m (far D l) x k := by
      by_cases v : k = 1
      · subst k
        exact (one a).trans (one b).symm
      have n : ¬ k ∣ (1:ℤ) := silent (Or.inl rfl) p v
      have u : ¬ k ∣ avoid D l := fun y =>
        n ((dvd_add_left (dvd_mul_of_dvd_left (show k ∣ l from g) _)).mp y)
      rw [shift_arithmetic,shift_arithmetic]
      simp only [base,candidate,far,u,n,false_and]
    simp only [reply]
    split <;> split <;> tauto

theorem common_multiple (L : List Ask) : ∃ k : ℤ, 0 < k ∧ ∀ j ∈ L, modulus j ∣ k := by
  induction L with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons x l ih =>
    obtain ⟨k,a,u⟩ := ih
    have p : 0 < modulus x := by cases x with
      | measure => exact one_pos
      | test _ _ v => exact v
    refine ⟨k*modulus x,mul_pos a p,fun j g => ?_⟩
    rcases List.mem_cons.mp g with rfl|v
    · exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (u j v) _

theorem no_cap (D : Data) : ¬∃ P, decides D P := by
  rintro ⟨P,g⟩
  have a := g _ (starting D).1
  obtain ⟨L,b,r⟩ := a.1
  obtain ⟨k,p,f⟩ := common_multiple L
  let l := (|2*D.s-D.t|+1)*k
  have h : |2*D.s-D.t| < l := by
    have := abs_nonneg (2*D.s-D.t)
    exact lt_of_lt_of_le (by omega : |2*D.s-D.t| < |2*D.s-D.t|+1)
      (le_mul_of_one_le_right (by omega) p)
  have s := imitate r (U:=far D l)
    (fun j v => outside D h j (dvd_mul_of_dvd_right (f j v) _))
  have e := (a.2 _ _ r).mpr (starting D).2
  obtain ⟨u,w⟩ := distant D h
  exact w (((g _ u).2 _ _ s).mp e)

end SplitArithmetic.Cost
