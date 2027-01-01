import Klein.Family.Normalizer
/-! A four-face obstruction entirely inside the stabilizer.
The bound six is only the length needed by this finite test. -/
namespace Klein.Family
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

def reachable (i j : I) : ℕ → I → Bool
  | 0, k => k == 0
  | d+1, k => k == 0 || reachable i j d (times (invI i) k) ||
    reachable i j d (times (invI j) k)

/-- A six-step search determines a filter on the two labels.
A one bit in position j in row i allows the pair (i,j) to remain.
We need only the implication proved by pair_table. -/
def mask : I → ℕ :=
  ![0, 48, 384, 576, 8931298, 5254098, 12586936, 9447284, 4737780, 1597944, 208, 352,
    0, 672, 784, 0, 0, 0, 0, 784, 672, 0, 352, 208]

def allow (i j : I) := (mask i).testBit j.val

theorem pair_table : allI (fun i => allI (fun j =>
    decide (rootPair i j → allow i j = true ∨
      reachable i j 6 1 = true ∧ reachable i j 6 2 = true))) = true := by decide +kernel

theorem face_table : allI (fun i => allI (fun j => allI (fun k =>
    decide (allow i j = true → allow i k = true → allow j k = true →
      allow (times (invI i) j) (times (invI i) k) = true → reachable i j 2 k = true)))) =
    true := by decide +kernel

variable {p : ℕ} [Fact p.Prime] [Large p]

theorem reachable_fixes {i j : I} {x : X p} (a : el p i • x = x) (b : el p j • x = x)
    (d : ℕ) (k : I) (h : reachable i j d k = true) : el p k • x = x := by
  induction d generalizing k with
  | zero =>
    simp only [reachable,beq_iff_eq] at h
    rw [h,el_zero,one_smul]
  | succ n ih =>
    simp only [reachable,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with (rfl|h)|h
    · rw [el_zero,one_smul]
    · have e := ih _ h
      rwa [← times_ok,← inv_ok,mul_smul,inv_smul_eq_iff,a] at e
    · have e := ih _ h
      rwa [← times_ok,← inv_ok,mul_smul,inv_smul_eq_iff,b] at e

variable [Mixed p]
theorem possible_pair {i j k : I} (q : Quad 1 (el p i) (el p j) (el p k)) :
    allow i j = true := by
  rcases of_decide_eq_true (all_iff.mp (all_iff.mp pair_table i) j) q.pair with ok|⟨u,v⟩
  · exact ok
  obtain ⟨x,a,b,c⟩ := q.abc
  simp only [one_smul] at a b c
  have f := reachable_fixes a.symm b.symm 6
  rw [unique_axes x (f 1 u) (f 2 v)] at c
  exact False.elim (c ((fix_base _).mpr ⟨k,rfl⟩).symm)

theorem forbidden_in_H (i j k : I) (q : Quad 1 (el p i) (el p j) (el p k)) : False := by
  have m := q.move_a.shift (el p i)⁻¹ 1
  simp only [mul_one,inv_mul_cancel] at m
  rw [inv_ok,times_ok,times_ok] at m
  have t := of_decide_eq_true (all_iff.mp (all_iff.mp (all_iff.mp face_table i) j) k)
    (possible_pair q) (possible_pair q.swap_last) (possible_pair q.move_b) (possible_pair m)
  obtain ⟨x,a,b,c⟩ := q.abc
  simp only [one_smul] at a b c
  exact c (reachable_fixes a.symm b.symm 2 k t).symm

end Klein.Family
