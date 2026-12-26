module

public import SmithLayers.Universal

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {B D E F L A : Type} [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [Fintype E] [Fintype F]
  [Fintype L] {M : Matrix E B ℤ} {N : Matrix F D ℤ} {P : Matrix L A ℤ}

theorem Reform.trans (a : Reform M N) (b : Reform N P) : Reform M P := by
  obtain ⟨V,W,X,Y,v,w,x,y⟩ := a
  obtain ⟨S,T,R,U,s,t,r,u⟩ := b
  refine ⟨V * S,T * W,R * X,Y * U,?_,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc V S T, s, Matrix.mul_one, v]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc T W V, w, Matrix.mul_one, t]
  · rw [← Matrix.mul_assoc M, Matrix.mul_assoc R, ← Matrix.mul_assoc X, x, r]
  · rw [Matrix.mul_assoc, u, ← Matrix.mul_assoc, y, Matrix.mul_assoc]

theorem Reform.symm (a : Reform M N) : Reform N M := by
  obtain ⟨V,W,X,Y,v,w,x,y⟩ := a
  refine ⟨W,V,Y,X,w,v,?_,?_⟩
  · rw [← Matrix.mul_assoc, y, Matrix.mul_assoc, v, Matrix.mul_one]
  · rw [← x, ← Matrix.mul_assoc, Matrix.mul_assoc _ V, v, Matrix.mul_one]

theorem Reform.self (M : Matrix E B ℤ) [DecidableEq E] : Reform M M :=
  ⟨1,1,1,1,by simp⟩

theorem Reform.of_change (V : Matrix B D ℤ) (W : Matrix D B ℤ) (v : V * W = 1)
    (w : W * V = 1)
    (e : ∀ (G : Type) [AddCommGroup G] (x : B → G),
      act M x = 0 ↔ act N (act W x) = 0) :
    Reform M N := by
  have u : ∀ (G : Type) [AddCommGroup G] (x : D → G),
      act (M * V) x = 0 ↔ act N x = 0 := by
    intro G _ x
    rw [← compose, e, compose W V, w, identity]
  obtain ⟨X,l⟩ := factor_test (M := N) (N := M * V) (fun G _ x => (u G x).mp)
  obtain ⟨Y,r⟩ := factor_test (M := M * V) (N := N) (fun G _ x => (u G x).mpr)
  exact ⟨V,W,X,Y,v,w,l,r⟩

theorem inverse_of_bijective {W : Matrix D B ℤ} (bij : Function.Bijective W.mulVec) :
    ∃ V : Matrix B D ℤ, V * W = 1 ∧ W * V = 1 := by
  let f := LinearEquiv.ofBijective W.mulVecLin bij
  let V := LinearMap.toMatrix' f.symm.toLinearMap
  have ev (x : D → ℤ) : V.mulVec x = f.symm x := LinearMap.toMatrix'_mulVec _ _
  refine ⟨V,Matrix.mulVec_injective ?_,Matrix.mulVec_injective ?_⟩
  · funext x
    rw [← Matrix.mulVec_mulVec, ev, Matrix.one_mulVec]
    exact f.symm_apply_apply x
  · funext x
    rw [← Matrix.mulVec_mulVec, ev, Matrix.one_mulVec]
    exact f.apply_symm_apply x

def naturalMatrix (u : ∀ (G : Type) [AddCommGroup G], (B → G) → D → G) : Matrix D B ℤ :=
  Matrix.of (u (B → ℤ) (fun b => Pi.single b 1))

def Natural (u : ∀ (G : Type) [AddCommGroup G], (B → G) → D → G) : Prop :=
  ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (x : B → G) (d : D),
    u H (fun b => f (x b)) d = f (u G x d)

variable {u : ∀ (G : Type) [AddCommGroup G], (B → G) → D → G}

omit [Fintype D] [DecidableEq D] in
theorem Natural.matrix (nat : Natural u) (G : Type) [AddCommGroup G] (x : B → G) :
    u G x = act (naturalMatrix u) x := by
  funext d
  have e := nat (B → ℤ) G (evaluate x) (fun b => Pi.single b 1) d
  simp only [at_unit] at e
  exact e

theorem Natural.reform (nat : Natural u) (bij : Function.Bijective (u ℤ))
    (e : ∀ (G : Type) [AddCommGroup G] (x : B → G),
      act M x = 0 ↔ act N (u G x) = 0) :
    Reform M N := by
  have eq : u ℤ = (naturalMatrix u).mulVec :=
    funext fun x => (nat.matrix _ x).trans (act_integer _ _)
  obtain ⟨V,v,w⟩ := inverse_of_bijective (W := naturalMatrix u) (eq ▸ bij)
  refine Reform.of_change V (naturalMatrix u) v w ?_
  intro G _ x
  rw [e, nat.matrix]

omit [Fintype D] [DecidableEq D] in
theorem Reform.test {N : Matrix F B ℤ}
    (e : ∀ (G : Type) [AddCommGroup G] (x : B → G),
      act M x = 0 ↔ act N x = 0) : Reform M N := by
  refine Reform.of_change 1 1 (Matrix.one_mul _) (Matrix.one_mul _) ?_
  intro G _ x
  rw [identity, e]


end SmithLayers.Integral
