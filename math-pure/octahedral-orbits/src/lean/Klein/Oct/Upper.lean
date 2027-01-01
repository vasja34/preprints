import Klein.Oct.Interpret

namespace Klein.Oct
open V
variable {a b c d : G} {x y z : V}

theorem standard_of_quad (q : Quad 1 a b c) : ∃ x, Rep c x ∧ standard x.N := by
  obtain ⟨l,r,i,j,ha,_,hc,_,_⟩ := q.swap_last.normal
  rw [mul_one] at ha
  have hr : r = l⁻¹ := eq_inv_of_mul_eq_one_right ha
  have eq : l⁻¹ * el j * l = c := by rw [← hc,hr]; simp [mul_assoc]
  obtain ⟨v,h⟩ := rep_all l
  have t := ((rep_el j).change h.inv h).scale (inv_ne_zero h.ne)
  rw [eq] at t
  refine ⟨_,t,?_⟩
  rw [N_sc,N_prod,N_prod,show (cj v).N = v.N by simp [N,dot,cj]]
  have rj : v.N⁻¹^2 * (v.N * (root j).N * v.N) = (root j).N := by
    have := h.ne
    field_simp
  rw [rj]
  exact root_norm j

def Six (a b c : G) :=
  ∀ ⦃x y z : V⦄, Rep a x → Rep b y → Rep c z → minor x y z = 6

theorem six_rep (rx : Rep a x) (ry : Rep b y) (rz : Rep c z) :
    Six a b c ↔ minor x y z = 6 := by
  refine ⟨fun f => f rx ry rz,?_⟩
  intro h p q r hp hq hr
  obtain ⟨u,hu,rfl⟩ := rx.rescale hp
  obtain ⟨v,hv,rfl⟩ := ry.rescale hq
  obtain ⟨w,hw,rfl⟩ := rz.rescale hr
  simpa only [lift,prod_e,e_prod,h] using
    minor_covariant rep_one.ne rep_one.ne hu hv hw x y z

theorem six_shift (a b c l r : G) : Six (l*a*r) (l*b*r) (l*c*r) ↔ Six a b c := by
  obtain ⟨x,hx⟩ := rep_all a
  obtain ⟨y,hy⟩ := rep_all b
  obtain ⟨z,hz⟩ := rep_all c
  obtain ⟨p,hp⟩ := rep_all l
  obtain ⟨s,hs⟩ := rep_all r
  rw [six_rep (hx.change hp hs) (hy.change hp hs) (hz.change hp hs),six_rep hx hy hz]
  have e := minor_covariant hp.ne hs.ne one_ne_zero one_ne_zero one_ne_zero x y z
  simp only [sc_one,lift] at e
  rw [e]

theorem illegal_choice (q : Quad a b c d)
    (guard : Six a b c → Six a b d ∧ Six a c d ∧ Six b c d) : False := by
  obtain ⟨l,r,i,j,ha,hb,hc,out,q'⟩ := q.normal
  obtain ⟨v,rv,nv⟩ := standard_of_quad q'
  apply out
  apply checked q' rv nv
  have h1 := six_shift a b c l r
  have h2 := six_shift a b d l r
  have h3 := six_shift a c d l r
  have h4 := six_shift b c d l r
  rw [ha,hb,hc,six_rep rep_E (rep_el i) (rep_el j)] at h1
  rw [ha,hb,six_rep rep_E (rep_el i) rv] at h2
  rw [ha,hc,six_rep rep_E (rep_el j) rv] at h3
  rw [hb,hc,six_rep (rep_el i) (rep_el j) rv] at h4
  rwa [h1,h2,h3,h4]

theorem must_be_six (q : Quad a b c d) : Six a b c := by
  by_contra n
  exact illegal_choice q (fun h => False.elim (n h))

theorem no_quad (q : Quad a b c d) : False :=
  illegal_choice q fun _ =>
    ⟨must_be_six q.swap_last,must_be_six q.move_b,must_be_six q.move_a⟩

/-- The upper bound uses all tuple lengths, with repeated entries allowed. -/
theorem upper : RCLe G X 3 := by
  by_contra bad
  obtain ⟨w⟩ := hole_of_failure bad
  exact no_quad (hole_quad w)

end Klein.Oct
