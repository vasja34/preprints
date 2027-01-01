import Klein.Family.Projection

/-! Positive and negative certificates for projective equality.
Negative certificates test a gcd of all six minors. -/
namespace Klein.Family
open Q

def pick (a b : Q ℤ) : ℤ :=
  if a.r ≠ 0 then b.r else if a.i ≠ 0 then b.i else if a.j ≠ 0 then b.j else b.k

def matchLine (a b : Q ℤ) : Bool :=
  smooth (pick b b) && smooth (pick b a) && (sc (pick b b) a == sc (pick b a) b)

def minorList (a b : Q ℤ) : List ℤ :=
  [a.r*b.i-a.i*b.r,a.r*b.j-a.j*b.r,a.r*b.k-a.k*b.r,
    a.i*b.j-a.j*b.i,a.i*b.k-a.k*b.i,a.j*b.k-a.k*b.j]

def gcdList (l : List ℤ) : ℕ := l.foldr (fun a g => a.natAbs.gcd g) 0

def apart (a b : Q ℤ) : Bool := smooth (gcdList (minorList a b))

variable {p : ℕ} [Fact p.Prime] [Large p]
variable {a b : Q ℤ} {g h : G p}

theorem matched (ra : Rep g (red p a)) (rb : Rep h (red p b))
    (ok : matchLine a b = true) : g = h := by
  simp only [matchLine,Bool.and_eq_true,beq_iff_eq] at ok
  have e := ra.scale (smooth_ne ok.1.1)
  have f := rb.scale (smooth_ne ok.1.2)
  rw [red_sc,ok.2] at e
  rw [red_sc] at f
  exact e.unique f

omit [Large p] in
theorem cast_gcd_zero (l : List ℤ) (h : ∀ a ∈ l, (a : F p) = 0) :
    ((gcdList l : ℤ) : F p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd_natCast]
  induction l with
  | nil => exact dvd_zero _
  | cons x xs ih =>
    apply Nat.dvd_gcd
    · have t := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (h x (by simp))
      simpa using Int.natAbs_dvd_natAbs.mpr t
    · exact ih fun a ha => h a (by simp [ha])

theorem different (ra : Rep g (red p a)) (rb : Rep h (red p b))
    (ok : apart a b = true) : g ≠ h := by
  rintro rfl
  obtain ⟨t,_,e⟩ := ra.rescale rb
  have m := congrArg Q.r e
  have n := congrArg Q.i e
  have o := congrArg Q.j e
  have z := congrArg Q.k e
  simp only [red,sc] at m n o z
  apply smooth_ne (p:=p) ok
  apply cast_gcd_zero
  intro x hx
  simp only [minorList,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Int.cast_sub,Int.cast_mul,m,n,o,z] <;> ring

end Klein.Family
