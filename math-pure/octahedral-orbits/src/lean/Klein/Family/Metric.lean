import Klein.Family.Labels
/-! Ratio invariants and the integral face table. -/
namespace Klein.Family
open Q
variable {p : ℕ} [Fact p.Prime]
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def edge (a b : V p) : F p := 4*(a.dot b)^2 / (a.N*b.N)

def tri {R : Type} [CommRing R] (A B C d e f : R) : R :=
  8*(A*B*C + 2*d*e*f - A*f^2 - B*e^2 - C*d^2)

def minor (a b c : V p) : F p :=
  tri a.N b.N c.N (a.dot b) (a.dot c) (b.dot c) / (a.N*b.N*c.N)

def shortEdge (a b : V p) : Prop := edge a b = 0 ∨ edge a b = 1 ∨ edge a b = 2

def FaceOK (a b c : V p) : Prop :=
  shortEdge a b ∧ shortEdge a c ∧ shortEdge b c ∧
  (minor a b c = 2 ∨ minor a b c = 4 ∨ minor a b c = 6 ∨ minor a b c = 8) ∧
  (minor a b c = 6 → a.N = b.N → a.N ≠ c.N)

def lift (l r x : V p) := (l.prod x).prod r

theorem lift_dot (l r x y : V p) : (lift l r x).dot (lift l r y) = r.N*l.N*x.dot y := by
  rw [lift,lift,dot_prod_r,dot_prod_l,mul_assoc]
theorem lift_N (l r x : V p) : (lift l r x).N = r.N*l.N*x.N := lift_dot _ _ _ _

variable {l r : V p} {s t u : F p}

theorem edge_covariant (nl : l.N ≠ 0) (nr : r.N ≠ 0) (ns : s ≠ 0) (nt : t ≠ 0)
    (a b : V p) :
    edge (sc s (lift l r a)) (sc t (lift l r b)) = edge a b := by
  simp only [edge,N_sc,lift_N,dot_sc,lift_dot]
  rw [show 4 * (s*t*(r.N*l.N*a.dot b))^2 =
      ((s*t)*(r.N*l.N))^2 * (4*(a.dot b)^2) by ring,
    show s^2 * (r.N*l.N*a.N) * (t^2 * (r.N*l.N*b.N)) =
      ((s*t)*(r.N*l.N))^2 * (a.N*b.N) by ring]
  exact mul_div_mul_left _ _ (by simp [nl,nr,ns,nt])

theorem minor_covariant (nl : l.N ≠ 0) (nr : r.N ≠ 0) (ns : s ≠ 0) (nt : t ≠ 0)
    (nu : u ≠ 0) (a b c : V p) :
    minor (sc s (lift l r a)) (sc t (lift l r b)) (sc u (lift l r c)) = minor a b c := by
  simp only [minor,N_sc,lift_N,dot_sc,lift_dot]
  let m := r.N*l.N
  let d := (s*t*u)^2*m^3
  have hd : d ≠ 0 := by simp [d,m,nl,nr,ns,nt,nu]
  rw [show tri (s^2*(m*a.N)) (t^2*(m*b.N)) (u^2*(m*c.N)) (s*t*(m*a.dot b))
        (s*u*(m*a.dot c)) (t*u*(m*b.dot c)) =
        d * tri a.N b.N c.N (a.dot b) (a.dot c) (b.dot c) by unfold tri d; ring,
      show s^2*(m*a.N)*(t^2*(m*b.N))*(u^2*(m*c.N)) = d*(a.N*b.N*c.N) by unfold d; ring]
  exact mul_div_mul_left _ _ hd


def stamp (a b c : V p) : Prop :=
  shortEdge a b ∧ shortEdge a c ∧ shortEdge b c ∧
  (minor a b c = 2 ∨ minor a b c = 4 ∨ minor a b c = 6 ∨ minor a b c = 8) ∧
  (minor a b c = 6 → b.N = 8 ∨ c.N = 8)

def intEdge (a b : Q ℤ) : Prop :=
  4 * (a.dot b)^2 = 0 ∨ 4 * (a.dot b)^2 = a.N * b.N ∨ 4 * (a.dot b)^2 = 2 * (a.N * b.N)

def intMinor (a b c : Q ℤ) (d : ℤ) : Prop :=
  tri a.N b.N c.N (a.dot b) (a.dot c) (b.dot c) = d * (a.N*b.N*c.N)

def intStamp (a b c : Q ℤ) : Prop :=
  intEdge a b ∧ intEdge a c ∧ intEdge b c ∧
  (intMinor a b c 2 ∨ intMinor a b c 4 ∨ intMinor a b c 6 ∨ intMinor a b c 8) ∧
  (intMinor a b c 6 → b.N = 8 ∨ c.N = 8)

instance (a b c : Q ℤ) : Decidable (intStamp a b c) := by
  unfold intStamp intEdge intMinor
  infer_instance

theorem integer_table (i j : I) (h : rootPair i j) : intStamp E (root i) (root j) := by
  have t : allI (fun i => allI (fun j =>
    decide (rootPair i j → intStamp E (root i) (root j)))) = true := by decide +kernel
  exact of_decide_eq_true (all_iff.mp (all_iff.mp t i) j) h

theorem cast_edge {a b : Q ℤ} (na : (red p a).N ≠ 0) (nb : (red p b).N ≠ 0)
    (h : intEdge a b) : shortEdge (red p a) (red p b) := by
  have nz := mul_ne_zero na nb
  unfold shortEdge edge
  simp only [div_eq_iff nz,zero_mul,one_mul]
  simp only [red_dot,red_N]
  rcases h with h|h|h
  · left; simpa only [Int.cast_mul,Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using congrArg (fun t : ℤ => (t : F p)) h
  · right; left; simpa only [Int.cast_mul,Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using congrArg (fun t : ℤ => (t : F p)) h
  · right; right; simpa only [Int.cast_mul,Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using congrArg (fun t : ℤ => (t : F p)) h

theorem cast_minor {a b c : Q ℤ} {m : ℤ}
    (na : (red p a).N ≠ 0) (nb : (red p b).N ≠ 0) (nc : (red p c).N ≠ 0)
    (h : intMinor a b c m) : minor (red p a) (red p b) (red p c) = (m : F p) := by
  rw [minor, div_eq_iff (mul_ne_zero (mul_ne_zero na nb) nc)]
  simp only [red_dot,red_N]
  unfold intMinor tri at h
  unfold tri
  simpa using congrArg (fun t : ℤ => (t : F p)) h

theorem local_table [Large p] (i j : I) (h : rootPair i j) :
    stamp E (red p (root i)) (red p (root j)) := by
  have s := integer_table i j h
  have e : (red p E).N ≠ 0 := by rw [red_E,N_E]; exact four
  have ni := root_ne (p:=p) i
  have nj := root_ne (p:=p) j
  rw [←red_E]
  refine ⟨cast_edge e ni s.1,cast_edge e nj s.2.1,cast_edge ni nj s.2.2.1,?_⟩
  have cv := fun {m} => cast_minor (m:=m) e ni nj
  constructor
  · rcases s.2.2.2.1 with h|h|h|h
    · left; simpa using cv h
    · right; left; simpa using cv h
    · right; right; left; simpa using cv h
    · right; right; right; simpa using cv h
  · intro eq
    have mem : intMinor E (root i) (root j) 6 := by
      rcases s.2.2.2.1 with a|a|a|a
      · have n := (cv a).symm.trans eq
        norm_num at n
        exact False.elim (four (p:=p) (by linear_combination -n))
      · have n := (cv a).symm.trans eq
        norm_num at n
        exact False.elim (two (p:=p) (by linear_combination -n))
      · exact a
      · have n := (cv a).symm.trans eq
        norm_num at n
        exact False.elim (two (p:=p) (by linear_combination n))
    simp only [red_N]
    rcases s.2.2.2.2 mem with f|f
    · left; rw [f]; norm_num
    · right; rw [f]; norm_num

theorem unequal_norm [Large p] [Mixed p] (nl : l.N ≠ 0) (nr : r.N ≠ 0) (nt : t ≠ 0)
    {b : V p} (hb : b.N = 8) :
    (sc s (lift l r E)).N ≠ (sc t (lift l r b)).N := by
  intro eq
  have e : (E : V p).N = 4 := N_E
  rw [N_sc,N_sc,lift_N,lift_N,e,hb] at eq
  apply nonsquare_two (s/t)
  rw [div_pow,div_eq_iff (pow_ne_zero _ nt)]
  apply mul_right_cancel₀ (show r.N*l.N*4 ≠ 0 from
    mul_ne_zero (mul_ne_zero nr nl) four)
  rw [eq]
  ring

theorem stamp.lift_ok [Large p] [Mixed p] {b c : V p} (h : stamp E b c)
    (nl : l.N ≠ 0) (nr : r.N ≠ 0) (ns : s ≠ 0) (nt : t ≠ 0) (nu : u ≠ 0) :
    FaceOK (sc s (lift l r E)) (sc t (lift l r b)) (sc u (lift l r c)) := by
  unfold FaceOK shortEdge
  simp only [edge_covariant nl nr ns nt,edge_covariant nl nr ns nu,edge_covariant nl nr nt nu,
    minor_covariant nl nr ns nt nu]
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro hm eq
  rcases h.2.2.2.2 hm with hb|hc
  · exact False.elim (unequal_norm nl nr nt hb eq)
  · exact unequal_norm nl nr nu hc

end Klein.Family
