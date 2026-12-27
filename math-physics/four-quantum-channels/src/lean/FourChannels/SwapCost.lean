module

public import FourChannels.Propagation

@[expose] public section
noncomputable section

namespace FourChannels
open Equiv

variable {W : Type} [DecidableEq W] {U : Table W} {δ η : ℝ}

theorem Defect.conjugate {p : Perm W} {x y : W}
    (hp : Defect U p δ) (hs : Defect U (swap x y) η) :
    Defect U (swap (p x) (p y)) (η+2*δ) := by
  have h := (hp.mul hs).mul hp.inv
  rwa [mul_swap_eq_swap_mul, mul_inv_cancel_right,
    show δ + η + δ = η + 2*δ by ring] at h

theorem Defect.chain {x y z : W} {u v : ℕ} (hd : 0 ≤ δ)
    (h : Defect U (swap x y) (u*δ)) (g : Defect U (swap y z) (v*δ)) :
    Defect U (swap x z) ((u+2*v : ℕ)*δ) := by
  by_cases hxy : x = y
  · subst y
    exact g.weaken (mul_le_mul_of_nonneg_right (by exact_mod_cast (show v ≤ u+2*v by omega)) hd)
  by_cases hxz : x = z
  · rw [hxz,swap_self]
    intro a
    change ‖U a - U a‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  rw [swap_comm, ← swap_mul_swap_mul_swap hxy hxz]
  convert (g.mul h).mul g using 1
  push_cast
  ring

def align (p : Perm W) (a : W) := swap a (p a) * p

theorem align_here (p : Perm W) (a : W) : align p a a = a := by simp [align]

theorem align_fixed {p : Perm W} (a : W) {b : W} (h : p b = b) : align p a b = b := by
  by_cases e : a = b
  · subst a; exact align_here p b
  · have hne : b ≠ p a := by rw [← h]; exact p.injective.ne (Ne.symm e)
    simpa only [align,Perm.mul_apply,h] using swap_apply_of_ne_of_ne (Ne.symm e) hne

theorem swap_pattern (h : ∀ x y, Defect U (swap x y) δ) :
    PatternError U (4*δ) := by
  intro x y hs
  obtain ⟨p,rfl⟩ := hs.extend
  let q := align p x.a
  let r := align q x.b
  let s := align r x.i
  let t := align s x.j
  have ht : x.map t = x := by
    have ha : t x.a = x.a :=
      align_fixed _ (align_fixed _ (align_fixed _ (align_here _ _)))
    have hb : t x.b = x.b := align_fixed _ (align_fixed _ (align_here _ _))
    have hi : t x.i = x.i := align_fixed _ (align_here _ _)
    have hj : t x.j = x.j := align_here _ _
    simp [Quad.map,ha,hb,hi,hj]
  have h1 (f : Perm W) (a : W) :
      dist (U (x.map (align f a))) (U (x.map f)) ≤ δ := by
    rw [dist_eq_norm_sub]
    exact h a (f a) (x.map f)
  have step (f g j : Perm W) {u v : ℝ}
      (hf : dist (U (x.map f)) (U (x.map g)) ≤ u)
      (hg : dist (U (x.map g)) (U (x.map j)) ≤ v) :
      dist (U (x.map f)) (U (x.map j)) ≤ u+v :=
    (dist_triangle _ _ _).trans (add_le_add hf hg)
  have e := step t s p (h1 s x.j)
    (step s r p (h1 r x.i) (step r q p (h1 q x.b) (h1 p x.a)))
  rwa [ht,dist_eq_norm_sub,show δ+(δ+(δ+δ)) = 4*δ by ring] at e

section Box

variable {T : Table Bit}

def mirror : Perm Box :=
  ⟨fun x => (x.2.1,x.1,x.2.2), fun x => (x.2.1,x.1,x.2.2), fun _ => rfl, fun _ => rfl⟩

theorem cube_mirror (T : Table Bit) : Covariant (cube T) mirror := by
  intro x
  exact congrArg (fun u => u * T (x.map fun w => w.2.2)) (mul_comm _ _)

theorem low_to_pattern (hd : 0 ≤ δ)
    (h : ∀ x y : Bit, Defect (cube T) (swap (x,y,0) (x,y,1)) δ) :
    PatternError (cube T) (20*δ) := by
  have high (y z : Bit) : Defect (cube T) (swap (0,y,z) (1,y,z)) δ := by
    have v := (cube_rotate T).exact.conjugate (h y z)
    rw [mul_zero,add_zero] at v
    exact v
  have mid (x z : Bit) : Defect (cube T) (swap (x,0,z) (x,1,z)) δ := by
    have v := (cube_rotate T).exact.conjugate (high z x)
    rw [mul_zero,add_zero] at v
    exact v
  have connect (f : Bit → Box) (e : Defect (cube T) (swap (f 0) (f 1)) δ) (i j : Bit) :
      Defect (cube T) (swap (f i) (f j)) ((1 : ℕ)*δ) := by
    rw [Nat.cast_one,one_mul]
    by_cases hne : i = j
    · rw [hne,swap_self]
      intro x
      change ‖cube T x - cube T x‖ ≤ δ
      rwa [sub_self,norm_zero]
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · exact e
    · rw [swap_comm]; exact e
    · exact False.elim (hne rfl)
  rw [show 20*δ = 4*((↑(1+2*1+2*1 : ℕ) : ℝ)*δ) by norm_num; ring]
  apply swap_pattern
  rintro ⟨a,b,c⟩ ⟨i,j,k⟩
  exact Defect.chain hd
    (Defect.chain hd (connect (fun z => (z,b,c)) (high b c) a i)
      (connect (fun z => (i,z,c)) (mid i c) b j))
    (connect (fun z => (i,j,z)) (h i j) c k)

theorem bit_error (hd : 0 ≤ δ) (h : Defect (cube T) bitShift δ) :
    PatternError (cube T) (140*δ) := by
  have hr := (cube_rotate T).exact
  have he : Defect (cube T) edge (3*δ) := by
    rw [get_edge]
    convert ((hr.inv.mul h).mul hr).mul (h.pow 2).inv using 1
    push_cast
    ring
  have hp : Defect (cube T) (bitShift^2) (2*δ) := by simpa using h.pow 2
  have hz : Defect (cube T) (swap (0,1,0) (0,1,1)) (7*δ) := by
    have e := hp.conjugate he
    rw [show 3*δ + 2*(2*δ) = 7*δ by ring] at e
    exact e
  rw [show 140*δ = 20*(7*δ) by ring]
  apply low_to_pattern (by linarith)
  intro a b
  fin_cases a <;> fin_cases b
  · exact he.weaken (by linarith)
  · exact hz
  · exact ((cube_mirror T).exact.conjugate hz).weaken (by linarith)
  · exact (hp.inv.conjugate he).weaken (by linarith)

theorem first_error (h : Channel T) (d : Defect T flip δ) :
    Defect (cube T) first δ := by
  intro x
  let a := x.map Prod.fst
  let b := x.map (fun w => w.2.1)
  let c := x.map (fun w => w.2.2)
  change ‖T (a.map flip)*T b*T c - T a*T b*T c‖ ≤ δ
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul]
  exact ((mul_le_of_le_one_right (by positivity) (h.bounded c)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (h.bounded b))).trans (d a)

theorem edge_error (h : Channel T) (d : Defect T flip δ) (e : Defect (cube T) edge η) :
    PatternError (cube T) (20*(η+4*δ)) := by
  have hd := (norm_nonneg _).trans (d (.const 0))
  have hη := (norm_nonneg _).trans (e (.const (0,0,0)))
  have f := first_error h d
  have m : Defect (cube T) (mirror * first * mirror) δ := by
    have g := (cube_mirror T).exact
    simpa using (g.mul f).mul g
  apply low_to_pattern (by linarith)
  intro a b
  fin_cases a <;> fin_cases b
  · exact e.weaken (by linarith)
  · exact (m.conjugate e).weaken (by linarith)
  · exact (f.conjugate e).weaken (by linarith)
  · exact ((f.mul m).conjugate e).weaken (by linarith)

end Box
end FourChannels
