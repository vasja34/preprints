import Klein.Family.Directions

/-! Outside characteristic p, every nonidentity rotation fixes exactly two directions. -/
namespace Klein.Family
open Q MulAction
set_option maxHeartbeats 1200000
variable {p : ℕ} [Fact p.Prime] {g : G p} {x : V p}

def unip (v : V p) (s : F p) : V p := e.plus (sc s v)

theorem line_mul {v : V p} (h : v.r = 0) (n : v.N = 0) (t u : F p) :
    (unip v t).prod (unip v u) = unip v (t+u) := by
  unfold unip
  rw [plus_prod,e_prod,prod_plus,prod_e,sc_prod,prod_sc,pure_square h,n]
  ext <;> simp [plus,sc,e] <;> ring

theorem isotropic_order (r : Rep g x) (n : x.tail.N = 0) : g^p = 1 := by
  have h : x.r ≠ 0 := by
    intro e'
    have := r.ne
    rw [tail_norm,e',n] at this
    simp at this
  let v := sc x.r⁻¹ x.tail
  have u : v.r = 0 := by simp [v,sc,tail]
  have nv : v.N = 0 := by unfold v; rw [N_sc,n,mul_zero]
  have z : unip v 0 = e := by ext <;> simp [unip,e,plus,sc]
  have m : Rep g (unip v 1) := by
    rw [show unip v 1 = sc x.r⁻¹ x by ext <;> simp [unip,e,plus,sc,v,tail,inv_mul_cancel₀ h]]
    exact r.scale (inv_ne_zero h)
  have t (k : ℕ) : Rep (g^k) (unip v k) := by
    induction k with
    | zero => rw [pow_zero,Nat.cast_zero,z]; exact rep_one
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ,← line_mul u nv]
      exact ih.mul m
  have a := t p
  rw [ZMod.natCast_self,z] at a
  exact a.unique rep_one

theorem tail_comm (a : V p) : x.prod a = a.prod x ↔ x.tail.prod a = a.prod x.tail := by
  have h : x = (sc x.r Q.e).plus x.tail := by ext <;> simp [Q.e,plus,sc,tail]
  have t : x.prod a = (sc x.r a).plus (x.tail.prod a) := by
    conv => lhs; rw [h,plus_prod,sc_prod,e_prod]
  have u : a.prod x = (sc x.r a).plus (a.prod x.tail) := by
    conv => lhs; rw [h,prod_plus,prod_sc,prod_e]
  rw [t,u]
  constructor
  · intro b
    ext
    · exact add_left_cancel (congrArg Q.r b)
    · exact add_left_cancel (congrArg Q.i b)
    · exact add_left_cancel (congrArg Q.j b)
    · exact add_left_cancel (congrArg Q.k b)
  · intro eq; rw [eq]

variable [Large p]

theorem parallel (a b : Direction p) (h : a.vec.prod b.vec = b.vec.prod a.vec) :
    ∃ t, b.vec = sc t a.vec := by
  let x := a.vec
  let y := b.vec
  have u : x.r = 0 := a.pure
  have v : y.r = 0 := b.pure
  have he : (x.prod y).plus (y.prod x) = sc (-2*x.dot y) e := by
    ext <;> simp [plus,prod,sc,e,dot,u,v] <;> ring
  change x.prod y = y.prod x at h
  have eq : sc 2 (x.prod y) = sc (-2*x.dot y) e := by
    rw [← he,← h]
    ext <;> simp [sc,plus,two_mul]
  have m := congrArg (fun z => x.prod z) eq
  simp only [prod_sc,← prod_assoc,pure_square u,sc_prod,e_prod,prod_e,sc_mul] at m
  have n := mul_ne_zero two (neg_ne_zero.mpr a.ne)
  refine ⟨(2 * -x.N)⁻¹ * (-2 * x.dot y),?_⟩
  change y = sc _ x
  rw [← sc_mul,← m,sc_mul,inv_mul_cancel₀ n,sc_one]

def Direction.opposite (a : Direction p) : Direction p :=
  ⟨sc (-1) a.vec,by simp [sc,a.pure],by simpa [N_sc] using a.unit⟩

theorem Direction.distinct (a : Direction p) : a ≠ a.opposite := by
  intro h
  have u := congrArg (fun b : Direction p => b.vec) h
  change a.vec = sc (-1) a.vec at u
  have i : a.vec.i = 0 := neg_eq_imp (by simpa [sc] using congrArg Q.i u)
  have j : a.vec.j = 0 := neg_eq_imp (by simpa [sc] using congrArg Q.j u)
  have k : a.vec.k = 0 := neg_eq_imp (by simpa [sc] using congrArg Q.k u)
  exact a.ne (by simp [N,dot,a.pure,i,j,k])

variable [Mixed p]
theorem normalize_tail (r : Rep g x) (n : x.tail.N ≠ 0) :
    ∃ z, Rep g z ∧ (z.tail.N = 1 ∨ z.tail.N = 2) := by
  by_cases s : IsSquare x.tail.N
  · obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp s
    have z : a ≠ 0 := fun h => n (by simp [ha,h])
    exact ⟨_,r.scale (inv_ne_zero z),Or.inl (by rw [tail_sc,N_sc,ha]; field_simp)⟩
  · obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp (two_nonsquares two_not_square s)
    have z : a ≠ 0 := fun h => mul_ne_zero two n (by rw [ha,h]; simp)
    refine ⟨_,r.scale (mul_ne_zero two (inv_ne_zero z)),Or.inr ?_⟩
    rw [tail_sc,N_sc]
    field_simp
    linear_combination 2*ha

theorem norm_sign (a b : Direction p) (t : F p) (h : b.vec = sc t a.vec) : t = 1 ∨ t = -1 := by
  have e := congrArg Q.N h
  rw [N_sc] at e
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rcases a.unit with u|u <;> rcases b.unit with v|v <;> rw [u,v] at e <;> rw [one_pow]
  · simpa using e.symm
  · exact False.elim (nonsquare_two t (by simpa using e.symm))
  · apply False.elim
    apply nonsquare_two (2*t)
    linear_combination -2*e
  · exact mul_right_cancel₀ two (by rw [← e,one_mul])

theorem two_fixed_directions (ng : g^p ≠ 1) : Nat.card (fixedBy (Direction p) g) = 2 := by
  obtain ⟨x,r⟩ := rep_all g
  obtain ⟨z,rz,u⟩ := normalize_tail r (fun h => ng (isotropic_order r h))
  let a : Direction p := ⟨z.tail,rfl,u⟩
  have e : fixedBy (Direction p) g = {a,a.opposite} := by
    ext b
    change g • b = b ↔ b = a ∨ b = a.opposite
    rw [Direction.fixed b rz,tail_comm]
    constructor
    · intro h
      obtain ⟨t,m⟩ := parallel a b h
      rcases norm_sign a b t m with rfl|rfl
      · exact Or.inl (Direction.ext (by rwa [sc_one] at m))
      · exact Or.inr (Direction.ext m)
    · rintro (rfl|rfl)
      · rfl
      · exact (prod_sc _ _ _).trans (sc_prod _ _ _).symm
  rw [e]
  exact Set.ncard_pair a.distinct

end Klein.Family

