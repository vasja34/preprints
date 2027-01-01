import Klein.Family.Metric
import Klein.Family.Lower

/-! A face has three agreeing transformations and the fourth dissenting.
The input point may change with the face. -/
namespace Klein.Family
open Q MulAction
variable {p : ℕ} [Fact p.Prime] [Large p]
def Meet (a b c d : G p) :=
  ∃ x : X p, a • x = b • x ∧ a • x = c • x ∧ a • x ≠ d • x

structure Quad (a b c d : G p) : Prop where
  abc : Meet a b c d
  abd : Meet a b d c
  acd : Meet a c d b
  bcd : Meet b c d a

variable {a b c d : G p} {x y z : V p}

theorem Meet.swap (h : Meet a b c d) : Meet b a c d := by
  obtain ⟨p,hp,hq,hm⟩ := h
  exact ⟨p,hp.symm,hp.symm.trans hq,hp ▸ hm⟩

theorem Meet.last (h : Meet a b c d) : Meet a c b d := by
  obtain ⟨p,hp,hq,hm⟩ := h
  exact ⟨p,hq,hp,hm⟩

theorem Quad.swap_last (h : Quad a b c d) : Quad a b d c :=
  ⟨h.abd,h.abc,h.acd.last,h.bcd.last⟩

theorem Quad.move_b (h : Quad a b c d) : Quad a c d b :=
  ⟨h.acd,h.abc.last,h.abd.last,h.bcd.swap.last⟩

theorem Quad.move_a (h : Quad a b c d) : Quad b c d a :=
  ⟨h.bcd,h.abc.swap.last,h.abd.swap.last,h.acd.swap.last⟩

theorem Meet.shift (h : Meet a b c d) (l r : G p) :
    Meet (l*a*r) (l*b*r) (l*c*r) (l*d*r) := by
  obtain ⟨p,h1,h2,h3⟩ := h
  refine ⟨r⁻¹ • p,?_⟩
  simp only [mul_smul,smul_inv_smul]
  exact ⟨congrArg (fun x => l • x) h1,congrArg (fun x => l • x) h2,
    fun eq => h3 (MulAction.injective l eq)⟩

theorem Quad.shift (h : Quad a b c d) (l r : G p) :
    Quad (l*a*r) (l*b*r) (l*c*r) (l*d*r) :=
  ⟨h.abc.shift l r,h.abd.shift l r,h.acd.shift l r,h.bcd.shift l r⟩

theorem Quad.normal (h : Quad a b c d) :
    ∃ l r : G p, ∃ i j : I, l*a*r = 1 ∧ l*b*r = el p i ∧ l*c*r = el p j ∧
      l*d*r ∉ H p ∧ Quad 1 (el p i) (el p j) (l*d*r) := by
  obtain ⟨pt,h1,h2,h3⟩ := h.abc
  obtain ⟨r,rfl⟩ := MulAction.exists_smul_eq (G p) (base p) pt
  let l := r⁻¹ * a⁻¹
  have eq (g : G p) : l*g*r ∈ H p ↔ a • r • base p = g • r • base p := by
    have q := (inside_stab (base p) r (a⁻¹*g)).trans (diff_fix _ _ _)
    rw [show stabilizer (G p) (base p) = H p from stabilizer_quotient (H p)] at q
    simpa only [Inside,l,mul_assoc] using q
  obtain ⟨i,hi⟩ := (show ∃ i, el p i = l*b*r from (eq b).mpr h1)
  obtain ⟨j,hj⟩ := (show ∃ j, el p j = l*c*r from (eq c).mpr h2)
  have ha : l*a*r = 1 := by simp [l,mul_assoc]
  refine ⟨l,r,i,j,ha,hi.symm,hj.symm,fun m => h3 ((eq d).mp m),?_⟩
  simpa only [ha,← hi,← hj] using h.shift l r

theorem Quad.pair {i j : I} (h : Quad 1 (el p i) (el p j) d) : rootPair i j := by
  obtain ⟨pos,hp,_,mp⟩ := h.abd
  obtain ⟨q,hq,_,mq⟩ := h.acd
  obtain ⟨w,hw,_,mw⟩ := h.bcd
  simp only [one_smul] at hp hq mp mq mw
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact mq (by rw [el_zero,one_smul])
  · rintro rfl
    exact mp (by rw [el_zero,one_smul])
  · rintro rfl
    exact mp hp
  · intro e
    apply mp
    rw [← e,← times_ok,mul_smul,← hp,← hp]
  · intro e
    apply mq
    rw [← e,← times_ok,mul_smul,← hq,← hq]
  · intro e
    have t : el p i * el p j = 1 := by rw [times_ok,e,el_zero]
    apply mp
    apply MulAction.injective (el p i)
    dsimp only
    rw [← mul_smul,t,one_smul,← hp]

theorem Quad.geometry [Mixed p] (h : Quad a b c d) (rx : Rep a x) (ry : Rep b y) (rz : Rep c z) :
    FaceOK x y z := by
  obtain ⟨l,r,i,j,ha,hb,hc,_,q⟩ := h.normal
  obtain ⟨v,pv⟩ := rep_all l⁻¹
  obtain ⟨w,pw⟩ := rep_all r⁻¹
  have f {g k : G p} {m : V p} (eq : l*g*r = k) (s : Rep k m) :
      Rep g (lift v w m) := by
    subst k
    simpa [mul_assoc,lift] using s.change pv pw
  obtain ⟨t,ht,rfl⟩ := (f ha rep_E).rescale rx
  obtain ⟨u,hu,rfl⟩ := (f hb (rep_el i)).rescale ry
  obtain ⟨v',hv,rfl⟩ := (f hc (rep_el j)).rescale rz
  exact (local_table i j q.pair).lift_ok pv.ne pw.ne ht hu hv

theorem hole_quad (w : Hole (G p) (X p)) : Quad (w.g 0) (w.g 1) (w.g 2) (w.g 3) := by
  have f (a b c d : Fin 4) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
      Meet (w.g a) (w.g b) (w.g c) (w.g d) := by
    refine ⟨w.x d,?_⟩
    rw [w.hit a d ad,w.hit b d bd,w.hit c d cd]
    exact ⟨rfl,rfl,Ne.symm (w.miss d)⟩
  constructor <;> apply f <;> decide

end Klein.Family
