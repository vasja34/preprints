import Klein.Oct.Subgroup

/-! Projective Gram invariants. All calculations take place in the field. -/
namespace Klein.Oct
open V
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def edge (a b : V) : F := 4*(a.dot b)^2 / (a.N*b.N)

def tri (A B C d e f : F) : F :=
  8*(A*B*C + 2*d*e*f - A*f^2 - B*e^2 - C*d^2)

def minor (a b c : V) : F :=
  tri a.N b.N c.N (a.dot b) (a.dot c) (b.dot c) / (a.N*b.N*c.N)

def shortEdge (a b : V) : Prop := edge a b = 0 ∨ edge a b = 1 ∨ edge a b = 2

def FaceOK (a b c : V) : Prop :=
  shortEdge a b ∧ shortEdge a c ∧ shortEdge b c ∧
  (minor a b c = 2 ∨ minor a b c = 4 ∨ minor a b c = 6 ∨ minor a b c = 8) ∧
  (minor a b c = 6 → a.N = b.N → a.N ≠ c.N)

def lift (l r x : V) := (l.prod x).prod r

theorem lift_dot (l r x y : V) : (lift l r x).dot (lift l r y) = r.N*l.N*x.dot y := by
  rw [lift,lift,dot_prod_r,dot_prod_l,mul_assoc]
theorem lift_N (l r x : V) : (lift l r x).N = r.N*l.N*x.N := lift_dot _ _ _ _

variable {l r : V} {s t u : F}

theorem edge_covariant (nl : l.N ≠ 0) (nr : r.N ≠ 0) (ns : s ≠ 0) (nt : t ≠ 0)
    (a b : V) :
    edge (sc s (lift l r a)) (sc t (lift l r b)) = edge a b := by
  simp only [edge,N_sc,lift_N,dot_sc,lift_dot]
  rw [show 4 * (s*t*(r.N*l.N*a.dot b))^2 =
      ((s*t)*(r.N*l.N))^2 * (4*(a.dot b)^2) by ring,
    show s^2 * (r.N*l.N*a.N) * (t^2 * (r.N*l.N*b.N)) =
      ((s*t)*(r.N*l.N))^2 * (a.N*b.N) by ring]
  exact mul_div_mul_left _ _ (by simp [nl,nr,ns,nt])

theorem minor_covariant (nl : l.N ≠ 0) (nr : r.N ≠ 0) (ns : s ≠ 0) (nt : t ≠ 0)
    (nu : u ≠ 0) (a b c : V) :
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

def rootPair (i j : I) : Prop :=
  i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ times i i ≠ j ∧ times j j ≠ i ∧ times i j ≠ 0

instance (i j : I) : Decidable (rootPair i j) := by unfold rootPair; infer_instance

def stamp (a b c : V) : Prop :=
  shortEdge a b ∧ shortEdge a c ∧ shortEdge b c ∧
  (minor a b c = 2 ∨ minor a b c = 4 ∨ minor a b c = 6 ∨ minor a b c = 8) ∧
  (minor a b c = 6 → b.N = 8 ∨ c.N = 8)

instance (a b c : V) : Decidable (stamp a b c) := by
  unfold stamp shortEdge
  infer_instance

theorem local_table (i j : I) (h : rootPair i j) : stamp E (root i) (root j) := by
  have t : allI (fun i => allI (fun j =>
    decide (rootPair i j → stamp E (root i) (root j)))) = true := by decide +kernel
  exact of_decide_eq_true (all_iff.mp (all_iff.mp t i) j) h

theorem nonsquare_two (x : F) : x^2 ≠ 2 := by
  intro h
  have nx : x ≠ 0 := fun n => two (by rw [← h,n]; simp)
  have p : (2 : F)^86 = 1 := by
    rw [←h,←pow_mul]
    exact ZMod.pow_card_sub_one_eq_one nx
  exact (by decide +kernel : (2 : F)^86 ≠ 1) p

theorem unequal_norm (nl : l.N ≠ 0) (nr : r.N ≠ 0) (nt : t ≠ 0)
    {b : V} (hb : b.N = 8) :
    (sc s (lift l r E)).N ≠ (sc t (lift l r b)).N := by
  intro eq
  have e : E.N = 4 := by decide
  rw [N_sc,N_sc,lift_N,lift_N,e,hb] at eq
  apply nonsquare_two (s/t)
  rw [div_pow,div_eq_iff (pow_ne_zero _ nt)]
  apply mul_right_cancel₀ (show r.N*l.N*4 ≠ 0 from
    mul_ne_zero (mul_ne_zero nr nl) (by decide))
  rw [eq]
  ring

theorem stamp.lift_ok {b c : V} (h : stamp E b c)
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

end Klein.Oct
