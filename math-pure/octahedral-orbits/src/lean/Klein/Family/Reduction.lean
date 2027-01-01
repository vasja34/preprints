import Klein.Family.Check

/-! Sound reduction of the integer table, including the nonsquare obstruction. -/
namespace Klein.Family
open Q
set_option maxHeartbeats 1200000

def SquareCase (p : ℕ) := IsSquare (3 : F p) ∨ IsSquare (5 : F p) ∨ IsSquare (-7 : F p)

variable {p : ℕ} [Fact p.Prime] [Large p]

omit [Large p] in
theorem root_from_multiple {x k s : F p} (hk : k ≠ 0) (e : s^2 = x*k^2) :
    IsSquare x :=
  (isSquare_iff_exists_sq _).mpr ⟨s/k, by rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 2 hk)]⟩

theorem no_two [Mixed p] : ¬IsSquare (2 : F p) := by
  intro t
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp t
  exact nonsquare_two x hx.symm

theorem no_excluded [Mixed p] (nr : ¬SquareCase p) {d : ℤ} {s : F p}
    (e : (d : F p) = s^2) : excluded d = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have n16 : (16:F p) ≠ 0 := by simpa using smooth_ne (p:=p) (d:=16) (by decide)
  have n32 : (32:F p) ≠ 0 := by simpa using smooth_ne (p:=p) (d:=32) (by decide)
  simp only [excluded,Bool.or_eq_true,beq_iff_eq] at bad
  rcases bad with (((rfl|rfl)|rfl)|rfl)|rfl <;> norm_num at e
  · exact nr (.inr (.inr (root_from_multiple (s:=s) eight (by rw [←e]; ring))))
  · exact no_two (p:=p) (root_from_multiple (s:=s) n16 (by rw [←e]; ring))
  · exact nr (.inr (.inl (root_from_multiple (s:=s) four (by rw [←e]; ring))))
  · exact nr (.inl (root_from_multiple (s:=s) n16 (by rw [←e]; ring)))
  · exact no_two (p:=p) (root_from_multiple (s:=s) n32 (by rw [←e]; ring))

theorem standard_ne {n : ℤ} (h : std n) : (n : F p) ≠ 0 := by
  rcases h with rfl|rfl
  · simpa using four (p:=p)
  · simpa using eight (p:=p)

theorem possible_dot [Mixed p] {a b : V p} {m n : ℤ} (hm : std m) (hn : std n)
    (ma : a.N = (m : F p)) (nb : b.N = (n : F p)) (e : shortEdge a b) :
    ∃ j, a.dot b = (values m n j : F p) := by
  have div (b0 : F p) := div_eq_iff (c:=b0) (mul_ne_zero (standard_ne (p:=p) hm) (standard_ne hn)) (a:=4*(a.dot b)^2)
  unfold shortEdge edge at e
  rw [ma,nb] at e
  let x := a.dot b
  have z (h : x^2 = 0) : ∃ j, x = (values m n j : F p) := by
    refine ⟨0,?_⟩
    have eq : x = 0 := by by_contra f; exact pow_ne_zero 2 f h
    unfold values
    split <;> simp [eq]
  have s (q : F p) (h : x^2 = q^2) (e1 : (values m n 1 : F p) = q)
      (e2 : (values m n 2 : F p) = -q) : ∃ j, x = (values m n j : F p) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with st|st
    · exact ⟨1,st.trans e1.symm⟩
    · exact ⟨2,st.trans e2.symm⟩
  have reject (q : F p) (nq : q ≠ 0) (e : x^2 = 2*q^2) : False :=
    no_two (root_from_multiple nq e)
  rcases e with t|t|t
  · have h := div (b0:=0) |>.mp t
    rw [zero_mul] at h
    exact z ((mul_eq_zero.mp h).resolve_left four)
  · have h := div (b0:=1) |>.mp t
    change 4*x^2 = _ at h
    rcases hm with rfl|rfl <;> rcases hn with rfl|rfl <;> norm_num at h
    · exact s 2 (mul_left_cancel₀ four (by rw [h]; ring)) (by norm_num [values]) (by norm_num [values])
    · exact False.elim (reject 2 two (mul_left_cancel₀ four (by rw [h]; ring)))
    · exact False.elim (reject 2 two (mul_left_cancel₀ four (by rw [h]; ring)))
    · exact s 4 (mul_left_cancel₀ four (by rw [h]; ring)) (by norm_num [values]) (by norm_num [values])
  · have h := div (b0:=2) |>.mp t
    change 4*x^2 = _ at h
    rcases hm with rfl|rfl <;> rcases hn with rfl|rfl <;> norm_num at h
    · exact False.elim (reject 2 two (mul_left_cancel₀ four (by rw [h]; ring)))
    · exact s 4 (mul_left_cancel₀ four (by rw [h]; ring)) (by norm_num [values]) (by norm_num [values])
    · exact s 4 (mul_left_cancel₀ four (by rw [h]; ring)) (by norm_num [values]) (by norm_num [values])
    · exact False.elim (reject 4 four (mul_left_cancel₀ four (by rw [h]; ring)))

end Klein.Family
