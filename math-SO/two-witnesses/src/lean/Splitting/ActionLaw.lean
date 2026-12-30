import Splitting.Fork

namespace Splitting.Actions.ActionLaw

inductive Expr (n : Nat) where
  | var (i : Fin n)
  | zero
  | lin (r s : Int) (a b : Expr n)
  | mul (a b : Expr n)

inductive Body (n : Nat) where
  | eqn (a b : Expr n)
  | both (a b : Body n)
  | neg (a : Body n)

variable {n : Nat}

def eval (v : Fin n → SixMatrix) : Expr n → SixMatrix
  | .var i => v i
  | .zero => forkScalar 0
  | .lin r s a b => forkLinear r s (eval v a) (eval v b)
  | .mul a b => sixMul (eval v a) (eval v b)

def sat (v : Fin n → SixMatrix) : Body n → Prop
  | .eqn a b => eval v a = eval v b
  | .both a b => sat v a ∧ sat v b
  | .neg a => ¬ sat v a

def Realizes (a : Int) (b : Nat) (q : Body n) : Prop :=
  ∃ v, (∀ i, ForkWorld a b (v i)) ∧ sat v q

def Every (a : Int) (b : Nat) (q : Body n) : Prop :=
  ∀ v, (∀ i, ForkWorld a b (v i)) → sat v q

theorem eval_conj (P : SixMatrix) (hp : forkDet P = 1)
    (v : Fin n → SixMatrix) (e : Expr n) :
    eval (fun i => forkConj P (v i)) e = forkConj P (eval v e) := by
  induction e with
  | var => rfl
  | zero => exact (fork_conj_scalar P hp 0).symm
  | lin r s x y h k => simp only [eval, h, k, fork_conj_linear]
  | mul x y h k => simp only [eval, h, k, fork_conj_mul P hp]

theorem sat_conj (P : SixMatrix) (hp : forkDet P = 1)
    (v : Fin n → SixMatrix) (q : Body n) :
    sat (fun i => forkConj P (v i)) q ↔ sat v q := by
  induction q with
  | eqn => simp only [sat, eval_conj P hp, fork_conj_injective P hp]
  | both x y h k => exact and_congr h k
  | neg x h => exact not_congr h

theorem single (q : Body 1) (h : Realizes 1 2 q) :
    Realizes 2 2 q ∨ Realizes 1 3 q := by
  obtain ⟨v,hv,hq⟩ := h
  by_cases c : 3 ∣ (v 0).z
  · left
    refine ⟨v, ?_, hq⟩
    intro i
    have : i = 0 := by omega
    rw [this]
    exact (fork_multiple_branch _ (hv 0)).mpr c
  · obtain ⟨P,hp,ht⟩ := fork_unit_conjugate _ (hv 0) c
    right
    refine ⟨fun i => forkConj P (v i), ?_, (sat_conj P hp v q).mpr hq⟩
    intro i
    have : i = 0 := by omega
    rw [this]
    exact ht

theorem dual (a : Int) (b : Nat) (q : Body n) :
    Every a b (.neg q) ↔ ¬ Realizes a b q := by
  constructor
  · rintro h ⟨v,hw,hq⟩
    exact h v hw hq
  · exact fun h v hw hq => h ⟨v,hw,hq⟩

theorem single_universal (q : Body 1) (fst : Every 2 2 q) (snd : Every 1 3 q) :
    Every 1 2 q := by
  intro v hv
  by_cases hq : sat v q
  · exact hq
  rcases single (.neg q) ⟨v,hv,hq⟩ with ⟨w,h,h'⟩ | ⟨w,h,h'⟩
  · exact False.elim (h' (fst w h))
  · exact False.elim (h' (snd w h))

def root (m : Int) (i : Fin n) : Body n :=
  .both (.neg (.eqn (.var i) .zero))
    (.eqn (.lin 1 m (.mul (.mul (.var i) (.var i)) (.var i)) (.var i)) .zero)

def scale (d : Int) (A : SixMatrix) : SixMatrix :=
  ⟨d*A.x,d*A.y,d*A.z,d*A.w⟩

theorem cancel (d : Int) (hd : d ≠ 0) (A : SixMatrix) (h : scale d A = sixZero) :
    A = sixZero := by
  cases A
  simp only [scale, sixZero, SixMatrix.mk.injEq, Int.mul_eq_zero, hd, false_or] at *
  exact h

def cube (m : Int) (A : SixMatrix) :=
  forkLinear 1 m (sixMul (sixMul A A) A) A

theorem singular (m : Int) (A : SixMatrix) (h : forkDet A = 0) :
    cube m A = scale ((A.x+A.w)*(A.x+A.w)+m) A := by
  simp only [cube, forkLinear, sixMul, forkDet, scale, SixMatrix.mk.injEq] at *
  grind

theorem no_constant (m : Int) (hm : m > 0) (A : SixMatrix) :
    (A ≠ sixZero ∧ cube m A = sixZero) ↔ ForkSquare m A := by
  constructor
  · rintro ⟨hne,hc⟩
    have hd : forkDet A ≠ 0 := by
      intro h
      rw [singular m A h] at hc
      let u := A.x + A.w
      have hu : 0 ≤ u*u := by
        rcases Int.le_total 0 u with l | l
        · exact Int.mul_nonneg l l
        · exact Int.mul_nonneg_of_nonpos_of_nonpos l l
      exact hne (cancel (u*u+m) (by omega) A hc)
    let B := forkLinear 1 m (sixMul A A) sixId
    have mul : scale (forkDet A) B = sixMul (cube m A) (forkAdj A) := by
      simp only [B, forkLinear, sixMul, sixId, cube, forkAdj, scale, forkDet,
        SixMatrix.mk.injEq]
      grind
    rw [hc] at mul
    have hz : sixMul sixZero (forkAdj A) = sixZero := by simp [sixMul, sixZero]
    have eq := cancel _ hd B (mul.trans hz)
    simp only [B, forkLinear, ForkSquare, sixMul, sixId, sixZero, SixMatrix.mk.injEq,
      Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero] at eq ⊢
    omega
  · intro h
    unfold ForkSquare at h
    constructor
    · intro he
      rw [he] at h
      simp only [sixMul, sixZero, SixMatrix.mk.injEq] at h
      omega
    · unfold cube
      rw [h]
      simp only [sixMul, forkLinear, sixZero, SixMatrix.mk.injEq]
      grind

theorem root_iff (m : Int) (hm : m > 0) (v : Fin n → SixMatrix) (i : Fin n) :
    sat v (root m i) ↔ ForkSquare m (v i) :=
  no_constant _ hm (v i)

def separate : Body 2 := .both (root 3 0) (root 81 1)

theorem separate_iff (a : Int) (b : Nat) :
    Realizes a b separate ↔ ForkHas a b 3 ∧ ForkHas a b 81 := by
  constructor
  · rintro ⟨v,hv,h⟩
    change sat v (root 3 0) ∧ sat v (root 81 1) at h
    exact ⟨⟨v 0,hv 0,(root_iff _ (by decide) v 0).mp h.1⟩,
      ⟨v 1,hv 1,(root_iff _ (by decide) v 1).mp h.2⟩⟩
  · rintro ⟨⟨x,hx,h⟩,⟨y,hy,k⟩⟩
    let v : Fin 2 → SixMatrix := fun i => if i = 0 then x else y
    refine ⟨v, ?_, ?_⟩
    · intro i
      unfold v
      split
      · exact hx
      · exact hy
    · change sat v (root 3 0) ∧ sat v (root 81 1)
      exact ⟨(root_iff 3 (by decide) v 0).mpr h, (root_iff 81 (by decide) v 1).mpr k⟩

theorem two :
    Realizes 1 2 separate ∧ ¬ Realizes 2 2 separate ∧ ¬ Realizes 1 3 separate := by
  obtain ⟨s,⟨_,r⟩,⟨t,_⟩⟩ := fork_two_laws
  exact ⟨(separate_iff _ _).mpr s, fun h => t ((separate_iff _ _).mp h).1,
    fun h => r ((separate_iff _ _).mp h).2⟩

theorem two_universal :
    Every 2 2 (.neg separate) ∧ Every 1 3 (.neg separate) ∧
    ¬ Every 1 2 (.neg separate) :=
  ⟨(dual ..).mpr two.2.1, (dual ..).mpr two.2.2, fun h => (dual ..).mp h two.1⟩

theorem exact_boundary :
    (∀ q : Body 1, Realizes 1 2 q → Realizes 2 2 q ∨ Realizes 1 3 q) ∧
    (∃ q : Body 2, Realizes 1 2 q ∧ ¬ Realizes 2 2 q ∧ ¬ Realizes 1 3 q) ∧
    (∀ q : Body 1, Every 2 2 q → Every 1 3 q → Every 1 2 q) ∧
    (∃ q : Body 2, Every 2 2 q ∧ Every 1 3 q ∧ ¬ Every 1 2 q) :=
  ⟨single,⟨separate,two⟩,single_universal,⟨.neg separate,two_universal⟩⟩

end Splitting.Actions.ActionLaw
