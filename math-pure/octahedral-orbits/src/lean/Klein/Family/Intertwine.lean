import Klein.Family.Normalizer

/-! Conjugacy of ordered projective frames by two explicit reflections.
At each step the sum or the difference of the two unit vectors is nonsingular. -/
namespace Klein.Family
open Q
set_option maxHeartbeats 600000

namespace Q
variable {R : Type} [CommRing R]
def plus (a b : Q R) : Q R := ⟨a.r+b.r,a.i+b.i,a.j+b.j,a.k+b.k⟩
theorem plus_prod (a b c : Q R) : (a.plus b).prod c = (a.prod c).plus (b.prod c) := by
  ext <;> simp [prod,plus] <;> ring
theorem prod_plus (a b c : Q R) : a.prod (b.plus c) = (a.prod b).plus (a.prod c) := by
  ext <;> simp [prod,plus] <;> ring
theorem prod_assoc (a b c : Q R) : (a.prod b).prod c = a.prod (b.prod c) := by
  ext <;> simp [prod] <;> ring
theorem plus_comm (a b : Q R) : a.plus b = b.plus a := by
  ext <;> simp [plus,add_comm]
theorem parallelogram (a b : Q R) :
    (a.plus b).N + (a.plus (sc (-1) b)).N = 2*(a.N + b.N) := by
  simp only [plus,sc,N,dot]
  ring
theorem pure_square {a : Q R} (h : a.r = 0) : a.prod a = sc (-a.N) e := by
  ext <;> simp [prod,N,dot,sc,e,h] <;> ring
theorem anticommute {a b : Q R} (u : a.r = 0) (v : b.r = 0) (w : (a.prod b).r = 0) :
    b.prod a = sc (-1) (a.prod b) := by
  simp only [prod,u,v] at w
  ext <;> simp only [prod,sc,u,v]
  · linear_combination 2*w
  all_goals ring

end Q
variable {p : ℕ} [Fact p.Prime] [Large p] {g h l : G p} {a b c : V p}

theorem pure_lift (r : Rep g a) (inv : g*g = 1) (ne : g ≠ 1) : a.r = 0 := by
  have e₁ := r.inv
  rw [← eq_inv_of_mul_eq_one_left inv] at e₁
  obtain ⟨t,_,e₂⟩ := r.rescale e₁
  have t₀ := congrArg Q.r e₂
  change a.r = t * a.r at t₀
  by_contra k
  have t₁ : t = 1 := mul_right_cancel₀ k (by rw [← t₀,one_mul])
  rw [t₁,sc_one] at e₂
  have i : a.i = 0 := neg_eq_imp (congrArg Q.i e₂.symm)
  have j : a.j = 0 := neg_eq_imp (congrArg Q.j e₂.symm)
  have z : a.k = 0 := neg_eq_imp (congrArg Q.k e₂.symm)
  exact ne (r.prop rep_one a.r (by ext <;> simp [Q.e,sc,i,j,z]))

def UnitAxis (g : G p) := ∃ a, Rep g a ∧ a.r = 0 ∧ a.N = 1

theorem axis_of_product (t : G p) (inv : g*g = 1) (ne : g ≠ 1)
    (e : g*h = MulAut.conj t h) : UnitAxis g := by
  obtain ⟨x,rx⟩ := rep_all g
  obtain ⟨y,ry⟩ := rep_all h
  obtain ⟨z,rz⟩ := rep_all t
  obtain ⟨b,rb,hb⟩ := norm_conj rz ry
  rw [← e] at rb
  obtain ⟨s,ns,eq⟩ := (rx.mul ry).rescale rb
  rw [eq,N_sc,N_prod,← mul_assoc] at hb
  have norm : (sc s x).N = 1 := by
    rw [N_sc]
    exact mul_right_cancel₀ ry.ne (by rw [hb,one_mul])
  exact ⟨_,rx.scale ns,pure_lift (rx.scale ns) inv ne,norm⟩

theorem UnitAxis.conj (u : UnitAxis g) (t : G p) (inv : g*g = 1) (ne : g ≠ 1) :
    UnitAxis (MulAut.conj t g) := by
  obtain ⟨x,rx,_,nx⟩ := u
  obtain ⟨z,rz⟩ := rep_all t
  obtain ⟨b,rb,hb⟩ := norm_conj rz rx
  exact ⟨_,rb,pure_lift rb (by rw [← map_mul,inv,map_one])
    (fun e => ne ((MulAut.conj t).injective (by rw [e,map_one]))),hb.trans nx⟩

theorem choose_reflection (u : UnitAxis g) (v : UnitAxis h) :
    ∃ a b, Rep g a ∧ a.r = 0 ∧ a.N = 1 ∧ Rep h b ∧ b.r = 0 ∧ b.N = 1 ∧
      (a.plus b).N ≠ 0 := by
  obtain ⟨a,r,s,d⟩ := u
  obtain ⟨b,t,z,y⟩ := v
  by_cases n : (a.plus b).N = 0
  · have h₁ := parallelogram a b
    rw [d,y,n,zero_add] at h₁
    refine ⟨a,sc (-1) b,r,s,d,t.scale (neg_ne_zero.mpr one_ne_zero),by simp [sc,z],
      by simp [N_sc,y],?_⟩
    rw [h₁]
    convert four (p:=p) using 1
    norm_num
  · exact ⟨a,b,r,s,d,t,z,y,n⟩

omit [Large p] in
theorem reflect (r : Rep g a) (s : Rep h b) (u : a.r = 0) (v : b.r = 0)
    (n : a.N = b.N) (w : Rep l (a.plus b)) : MulAut.conj l g = h := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply (w.mul r).unique
  rw [plus_prod,pure_square u,n,plus_comm,← pure_square v,← prod_plus]
  exact s.mul w

theorem preserve (r : Rep g a) (s : Rep h b) (v : Rep l c)
    (ra : a.r = 0) (rb : b.r = 0) (rc : c.r = 0)
    (iv : g*l*(g*l) = 1) (ng : g*l ≠ 1) (iw : h*l*(h*l) = 1) (nh : h*l ≠ 1)
    {k : G p} (w : Rep k (a.plus b)) : MulAut.conj k l = l := by
  apply mul_inv_eq_iff_eq_mul.mpr
  symm
  apply (v.mul w).prop (w.mul v) (-1)
  rw [prod_plus,plus_prod,anticommute ra rc (pure_lift (r.mul v) iv ng),
    anticommute rb rc (pure_lift (s.mul v) iw nh)]
  ext <;> simp [plus,sc,add_comm]



theorem align {u v : G p} (au : UnitAxis u) (av : UnitAxis v)
    (iv : v*v = 1) (nv : v ≠ 1) (iw : v*u*(v*u) = 1) (nw : v*u ≠ 1) :
    ∃ t, MulAut.conj t u = el p 1 ∧ MulAut.conj t v = el p 2 := by
  have a₁ : UnitAxis (el p 1) := ⟨_,ri,rfl,by simp [qi,N,dot]⟩
  have a₂ : UnitAxis (el p 2) := ⟨_,rj,rfl,by simp [qj,N,dot]⟩
  obtain ⟨x,y,r,h,n,s,k,m,q⟩ := choose_reflection au a₁
  let l := project _ q
  have e₁ : MulAut.conj l u = el p 1 := reflect r s h k (n.trans m.symm) (rep_project _ q)
  obtain ⟨z,w,rz,hz,nz,rw,hw,mw,q'⟩ := choose_reflection (av.conj l iv nv) a₂
  let t := project _ q'
  have e₂ : MulAut.conj t (MulAut.conj l v) = el p 2 :=
    reflect rz rw hz hw (nz.trans mw.symm) (rep_project _ q')
  have w₁ : MulAut.conj l v * el p 1 = MulAut.conj l (v*u) := by rw [map_mul,e₁]
  have w₂ : el p 2 * el p 1 = el p 3 := by rw [times_ok,show times 2 1 = 3 by decide]
  have e₃ : MulAut.conj t (el p 1) = el p 1 := by
    apply preserve rz rw ri hz hw rfl _ _ _ _ (rep_project _ q')
    · rw [w₁,← map_mul,iw,map_one]
    · rw [w₁]
      exact fun h => nw ((MulAut.conj l).injective (by rw [h,map_one]))
    · rw [w₂,axis_square (by decide : Axis 3)]
    · rw [w₂]
      exact axis_nontrivial (by decide)
  refine ⟨t*l,?_,?_⟩
  · rw [map_mul,MulAut.mul_apply,e₁,e₃]
  · rw [map_mul,MulAut.mul_apply,e₂]

theorem align_embedding (f : H p →* G p) (nj : Function.Injective f) :
    ∃ t, MulAut.conj t (f (label p 1)) = el p 1 ∧ MulAut.conj t (f (label p 2)) = el p 2 := by
  let g : I → G p := fun i => f (label p i)
  have mul (i j : I) : g i * g j = g (times i j) := by
    unfold g
    rw [← map_mul,show label p i * label p j = label p (times i j) from Subtype.ext (times_ok i j)]
  have inv (i : I) : (g i)⁻¹ = g (invI i) := by
    unfold g
    rw [← map_inv,show (label p i)⁻¹ = label p (invI i) from Subtype.ext (inv_ok i)]
  have e : g 0 = 1 := by
    unfold g
    rw [show label p 0 = 1 from Subtype.ext el_zero,map_one]
  have ni (i : I) (a : Axis i) : g i ≠ 1 := fun h =>
    (axis_info a).2.1 (label_bij.1 (nj (h.trans e.symm)))
  have mi (i : I) (a : Axis i) : g i * g i = 1 := by rw [mul,(axis_info a).2.2,e]
  have au : UnitAxis (g 1) := by
    apply axis_of_product (h:=g 2) (g 4) (mi 1 (by decide)) (ni 1 (by decide))
    rw [MulAut.conj_apply,inv,mul,mul,mul]
    exact congrArg g (by decide +kernel)
  have av : UnitAxis (g 2) := by
    apply axis_of_product (h:=g 1) (g 7) (mi 2 (by decide)) (ni 2 (by decide))
    rw [MulAut.conj_apply,inv,mul,mul,mul]
    exact congrArg g (by decide +kernel)
  apply align au av (mi 2 (by decide)) (ni 2 (by decide))
  · rw [mul,show times 2 1 = 3 by decide]
    exact mi 3 (by decide)
  · rw [mul,show times 2 1 = 3 by decide]
    exact ni 3 (by decide)

end Klein.Family

