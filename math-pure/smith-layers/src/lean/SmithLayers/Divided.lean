module

public import SmithLayers.PairLift

@[expose] public section

noncomputable section
namespace SmithLayers.Duality

open SmithLayers.Integral Module
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {E F : Lattice M} {G H : Lattice N}
namespace Paired

variable (p : Paired E F G H) {s : Defect E F} {t : Defect G H}

def frac (x : Lift E F s) (y : N) : QZ := residue ((p.ev y x.a : ℚ) / x.n)

theorem symmetric (x : Lift E F s) (y : Lift G H t) :
    p.frac x y.x = p.flip.frac y x.x := by
  have eq : y.n * p.ev y.x x.a = x.n * p.ev y.a x.x := by
    calc
      _ = p.ev (y.n • y.x) x.a := by rw [map_smul];rfl
      _ = p.ev y.a x.a := by
        rw [← y.eq,map_add,LinearMap.add_apply,(p.h _).mp y.hb _ x.ha,add_zero]
      _ = p.ev y.a (x.a+x.b) := by rw [map_add,(p.g _).mp y.ha _ x.hb,add_zero]
      _ = _ := by rw [x.eq,map_smul,smul_eq_mul]
  unfold frac
  congr 1
  rw [div_eq_div_iff (Int.cast_ne_zero.mpr x.nz) (Int.cast_ne_zero.mpr y.nz),
    show p.flip.ev x.x y.a = p.ev y.a x.x from (p.co _ _).symm,mul_comm,
    mul_comm (p.ev y.a x.x : ℚ) _]
  exact_mod_cast eq

theorem vanish (x : Lift E F s) {y : N} (h : y ∈ G ⊔ H) : p.frac x y = 0 := by
  obtain ⟨a,v,b,u,rfl⟩ := Submodule.mem_sup.mp h
  have eq : p.ev (a+b) x.a = x.n * p.ev a x.x := by
    rw [map_add,LinearMap.add_apply,(p.h _).mp u _ x.ha,add_zero,←add_zero (p.ev a x.a),
      ←(p.g _).mp v _ x.hb,←map_add,x.eq,map_smul,smul_eq_mul]
  apply (residue_zero _).mpr
  refine ⟨p.ev a x.x,?_⟩
  rw [eq,Int.cast_mul,mul_comm,mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr x.nz)]

theorem replace (x : Lift E F s) {y z : N} (h : (G ⊔ H).mkQ y = (G ⊔ H).mkQ z) :
    p.frac x y = p.frac x z := by
  have e := p.vanish x ((Submodule.Quotient.eq _).mp h)
  rw [frac,map_sub,LinearMap.sub_apply,Int.cast_sub,sub_div,map_sub,sub_eq_zero] at e
  exact e

def pairing (s : Defect E F) (t : Defect G H) := p.frac (lift s) (lift t).x

theorem pairing_flip (s : Defect E F) (t : Defect G H) :
    p.pairing s t = p.flip.pairing t s := p.symmetric _ _

theorem eval_lifts (x : Lift E F s) {y : N} (h : (G ⊔ H).mkQ y = t.val) :
    p.pairing s t = p.frac x y := by
  rw [pairing_flip]
  exact (p.flip.replace (lift t) ((lift s).rep.trans x.rep.symm)).trans
    ((p.symmetric x (lift t)).symm.trans (p.replace x ((lift t).rep.trans h.symm)))

theorem right_add (s : Defect E F) (t u : Defect G H) :
    p.pairing s (t+u) = p.pairing s t + p.pairing s u := by
  have h : (G ⊔ H).mkQ ((lift t).x+(lift u).x) = (t+u).val := by
    rw [map_add,(lift t).rep,(lift u).rep];rfl
  rw [p.eval_lifts (lift s) h]
  simp only [pairing,frac,map_add,LinearMap.add_apply,Int.cast_add,add_div]

def link : Defect E F →+ Char (Defect G H) :=
  AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (p.pairing s) (p.right_add s))
    (by
      intro r s
      ext t
      exact (p.pairing_flip (r+s) t).trans ((p.flip.right_add t r s).trans
        (congrArg₂ (· + ·) (p.pairing_flip r t).symm (p.pairing_flip s t).symm)))

end Paired

/-- One nonzero Smith coordinate for E ⊕ F → M. The chosen source basis
    vector (e,f) maps to q • v, and the functional reads (d|E,0) there.
    The two displayed coordinates are k and ev d e. -/
theorem smith_block (p : Paired E F G H) (v e f : M) (q k : ℤ) (nz : q ≠ 0)
    (a : e ∈ E) (b : f ∈ F) (col : e+f = q • v) (d : N)
    (s : Defect E F) (t : Defect G H) (x : (E ⊔ F).mkQ (k • v) = s.val)
    (y : (G ⊔ H).mkQ d = t.val) :
    p.pairing s t = residue ((k : ℚ) * (p.ev d e : ℚ) / q) := by
  let l : Lift E F s := ⟨k • v,x,q,nz,k • e,E.smul_mem k a,k • f,F.smul_mem k b,
    by rw [←smul_add,col,smul_comm]⟩
  rw [p.eval_lifts l y]
  change residue (((p.ev d (k • e)) : ℚ) / q) = _
  rw [map_smul,smul_eq_mul,Int.cast_mul]

end SmithLayers.Duality
