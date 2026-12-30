import SplitArithmetic.Decoder

/-! The adversary chooses a second operator only after the finite
sequence on a fixed base operator has been determined. -/
namespace SplitArithmetic

def hidden (m a : ℤ) : Op := ⟨-m*a,-(1+m*a^2),m,m*a⟩

theorem hidden_data (m a : ℤ) :
    permitted m (hidden m a) ∧ trace (hidden m a) = 0 ∧ det (hidden m a) = m := by
  refine ⟨dvd_refl _, ?_, ?_⟩ <;> simp [trace, det, hidden]
  ring

theorem hidden_sign {m : ℤ} (h : 0 < m) (a : ℤ) : 0 < delta (hidden m a) := by
  rw [delta,(hidden_data m a).2.1,(hidden_data m a).2.2]
  omega

theorem hidden_unit {m : ℤ} (h : 0 < m) (a : ℤ) : reachAll (hidden m a) up ↔ a = 0 := by
  rw [at_unit]
  change |-(1+m*a^2)| = 1 ↔ _
  rw [abs_neg, abs_of_pos (by positivity : 0 < 1+m*a^2)]
  simp [h.ne']

theorem hidden_reply (m a r k : ℤ) (hk : 0 < k) (ha : k ∣ a) :
    shifted m (hidden m a) r k ↔ shifted m (hidden m 0) r k := by
  rw [shift_arithmetic,shift_arithmetic]
  by_cases h : k = 1
  · subst k
    simp only [hidden, one_dvd, true_and, mul_one, mul_zero]
    exact (dvd_sub_right (dvd_mul_right m a)).trans (dvd_sub_right (dvd_zero m)).symm
  have n : ¬k ∣ (1:ℤ) := fun y => h (le_antisymm (Int.le_of_dvd one_pos y) hk)
  have g : ¬k ∣ 1+m*a^2 := fun t =>
    n ((dvd_add_left (dvd_mul_of_dvd_right (dvd_pow ha (by decide : (2:ℕ) ≠ 0)) _)).mp t)
  simp only [hidden, dvd_neg, g, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero,
    n, false_and]

inductive Ask where
  | measure (r s : ℤ)
  | test (r k : ℤ) (hk : 0 < k)

def modulus : Ask → ℤ
  | .measure _ _ => 1
  | .test _ k _ => k

noncomputable def reply (m : ℤ) (T : Op) (q : Ask) : ℤ := by
  classical
  exact match q with
    | .measure r s => readings T r s
    | .test r k _ => if shifted m T r k then 1 else 0

theorem stable_reply (m a : ℤ) (q : Ask) (h : modulus q ∣ a) :
    reply m (hidden m a) q = reply m (hidden m 0) q := by
  cases q with
  | measure r s =>
    have p := (same_readings (hidden m a) (hidden m 0)).mpr
      ⟨(hidden_data m a).2.1.trans (hidden_data m 0).2.1.symm,
        (hidden_data m a).2.2.trans (hidden_data m 0).2.2.symm⟩
    simp only [reply, p]
  | test r k hk =>
    simp only [reply]
    have eq := hidden_reply m a r k hk h
    split <;> split <;> tauto

abbrev Program := List ℤ → Bool ⊕ Ask

inductive Stops (m : ℤ) (T : Op) (p : Program) : List ℤ → Bool → Prop
  | output {w b} (h : p w = .inl b) : Stops m T p w b
  | step {w b q} (h : p w = .inr q) (s : Stops m T p (reply m T q :: w) b) :
      Stops m T p w b

theorem replay {m : ℤ} {p : Program} {w : List ℤ} {b : Bool}
    (s : Stops m (hidden m 0) p w b) :
    ∃ M : ℤ, 0 < M ∧ ∀ a, M ∣ a → Stops m (hidden m a) p w b := by
  induction s with
  | output h => exact ⟨1,one_pos,fun _ _ => .output h⟩
  | @step w b q h _ ih =>
    obtain ⟨M,u,r⟩ := ih
    have g : 0 < modulus q := by
      cases q with
      | measure => exact one_pos
      | test _ _ hk => exact hk
    refine ⟨M*modulus q, mul_pos u g, fun a d => .step h ?_⟩
    rw [stable_reply m a q (dvd_of_mul_left_dvd d)]
    exact r a (dvd_of_mul_right_dvd d)

def Decides (m : ℤ) (p : Program) :=
  ∀ T, permitted m T → 0 < delta T →
    (∃ b, Stops m T p [] b) ∧ (∀ b, Stops m T p [] b → (b = true ↔ reachAll T up))

theorem no_decider {m : ℤ} (h : 0 < m) : ¬ ∃ p, Decides m p := by
  rintro ⟨p, ok⟩
  have r := ok _ (hidden_data m 0).1 (hidden_sign h 0)
  obtain ⟨b, e⟩ := r.1
  have btrue := (r.2 b e).mpr ((hidden_unit h 0).mpr rfl)
  obtain ⟨M,g,f⟩ := replay e
  have a := ok _ (hidden_data m M).1 (hidden_sign h M)
  exact g.ne' ((hidden_unit h M).mp ((a.2 b (f M (dvd_refl _))).mp btrue))

end SplitArithmetic
