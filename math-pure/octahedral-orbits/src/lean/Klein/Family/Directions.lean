import Klein.Family.Intertwine
import Klein.Family.Shears

/-! An auxiliary action on normalized trace-zero vectors.
We keep opposite vectors distinct. -/
namespace Klein.Family
open Q
namespace Q
variable {R : Type} [CommRing R]

def tail (a : Q R) : Q R := ⟨0,a.i,a.j,a.k⟩
theorem tail_self {a : Q R} (h : a.r = 0) : a.tail = a := by ext <;> simp [tail,h]
theorem tail_sc (t : R) (a : Q R) : (sc t a).tail = sc t a.tail := by ext <;> simp [tail,sc]
theorem tail_norm (a : Q R) : a.N = a.r^2 + a.tail.N := by simp [N,dot,tail]; ring
theorem prod_sc (s : R) (a b : Q R) : a.prod (sc s b) = sc s (a.prod b) := by
  ext <;> simp [prod,sc] <;> ring
theorem sc_prod (s : R) (a b : Q R) : (sc s a).prod b = sc s (a.prod b) := by
  ext <;> simp [prod,sc] <;> ring
theorem prod_cj (a : Q R) : a.prod a.cj = sc a.N e := by
  ext <;> simp [prod,cj,sc,N,dot,e] <;> ring
theorem trace_swap (a b : Q R) : (a.prod b).r = (b.prod a).r := by simp [prod]; ring

end Q

@[ext] structure Direction (p : ℕ) [Fact p.Prime] where
  vec : V p
  pure : vec.r = 0
  unit : vec.N = 1 ∨ vec.N = 2

variable {p : ℕ} [Fact p.Prime]

instance : Finite (Direction p) :=
  Finite.of_injective (fun d : Direction p => (d.vec.i,d.vec.j,d.vec.k)) (by
    intro x y h
    simp at h
    ext
    · rw [x.pure,y.pure]
    · exact h.1
    · exact h.2.1
    · exact h.2.2)

variable [Large p] {g : G p} {x : V p}

theorem Direction.ne (a : Direction p) : a.vec.N ≠ 0 := by
  rcases a.unit with h|h <;> rw [h]
  · exact one_ne_zero
  · exact two

noncomputable section
namespace Direction

omit [Large p] in
def rotate (a : Direction p) (r : Rep g x) : Direction p where
  vec := sc x.N⁻¹ ((x.prod a.vec).prod x.cj)
  pure := by
    change x.N⁻¹ * ((x.prod a.vec).prod x.cj).r = 0
    rw [trace_swap,← prod_assoc,cj_prod,sc_prod,e_prod]
    simp [sc,a.pure]
  unit := by
    rw [N_sc,N_prod,N_prod,N_cj,
      show x.N⁻¹^2 * (x.N * a.vec.N * x.N) = a.vec.N by have := r.ne; field_simp]
    exact a.unit

omit [Large p] in
theorem rotate_spec (a : Direction p) (r : Rep g x) :
    x.prod a.vec = (a.rotate r).vec.prod x := by
  change _ = (sc x.N⁻¹ ((x.prod a.vec).prod x.cj)).prod x
  rw [sc_prod,prod_assoc _ x.cj,cj_prod,prod_sc,prod_e,sc_mul,inv_mul_cancel₀ r.ne,sc_one]

omit [Large p] in
theorem unique (a b : Direction p) (r : Rep g x) (h : a.vec.prod x = b.vec.prod x) : a = b := by
  have e := congrArg (fun v : V p => sc x.N⁻¹ (v.prod x.cj)) h
  simp only [prod_assoc,prod_cj,prod_sc,prod_e,sc_mul,inv_mul_cancel₀ r.ne,sc_one] at e
  exact Direction.ext e

def move (g : G p) (a : Direction p) : Direction p := a.rotate (Classical.choose_spec (rep_all g))

theorem move_spec (a : Direction p) (r : Rep g x) : x.prod a.vec = (move g a).vec.prod x := by
  obtain ⟨t,_,h⟩ := (Classical.choose_spec (rep_all g)).rescale r
  rw [h,sc_prod,prod_sc,rotate_spec _ (Classical.choose_spec (rep_all g))]
  rfl

instance : MulAction (G p) (Direction p) where
  smul := move
  one_smul a := by
    have h := move_spec a rep_one
    rw [e_prod,prod_e] at h
    exact Direction.ext h.symm
  mul_smul u v a := by
    obtain ⟨x,r⟩ := rep_all u
    obtain ⟨y,s⟩ := rep_all v
    change move (u*v) a = move u (move v a)
    apply unique _ _ (r.mul s)
    rw [← move_spec a (r.mul s),prod_assoc,move_spec a s,← prod_assoc,
      move_spec (move v a) r,prod_assoc]

theorem fixed (a : Direction p) (r : Rep g x) :
    g • a = a ↔ x.prod a.vec = a.vec.prod x := by
  have e : x.prod a.vec = (g • a).vec.prod x := move_spec a r
  rw [e]
  exact ⟨fun h => by rw [h],unique _ _ r⟩

end Direction
end
end Klein.Family

