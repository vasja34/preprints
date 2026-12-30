import Splitting.SquareTests
namespace Splitting.Actions.Witness
open ActionLaw Cutoffs
variable {p : Int} {a : Bool → Int} {h : Nat}

/-- Two explicit positive representatives, with distinct square classes at p. -/
structure Directions (p : Int) (a : Bool → Int) : Prop where
  pos : ∀ s, 0 < a s
  unit : ∀ s, ¬ p ∣ a s
  apart : ∀ s (z : Int), ¬ p ∣ a s - a (!s)*z*z

def branch (s : Bool) : Int := if s then 1 else 2

theorem directions3 : Directions 3 branch := by
  constructor
  · intro s;cases s <;> decide
  · intro s;cases s <;> decide
  intro s z
  have hr : z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod, Int.mul_emod (branch (!s)) z]
  cases s <;> rcases hr with he | he | he <;> rw [he] <;> decide

def Exact (n : Nat) (p : Int) (a : Bool → Int) (h : Nat) (P : Profile) : Prop :=
  ∃ q : Body n, P = prof p a h q

def AnyArity (p : Int) (a : Bool → Int) (h : Nat) (P : Profile) : Prop :=
  ∃ n, Exact n p a h P

theorem realize_side (pr : PrimeBlock p) (da : Directions p a) (s : Bool)
    (j h : Nat) (hj : j+1 ≤ h) :
    Exact 1 p a h (cut (if s then (h,j+1) else (j+1,h))) := by
  refine ⟨root (oddM p (a s) j) 0,?_⟩
  funext d i
  apply propext
  unfold prof
  rw [one_root p _ _ (odd_pos pr (da.pos s) j)]
  by_cases e : d=s
  · subst d
    have k := odd_hit p (a s) i j
    cases s <;> simp [cut] at * <;> exact fun _ _ => k
  · have eq : d = (!s) := by cases d <;> cases s <;> simp_all
    rw [eq,off_diagonal pr (da.unit (!s)) (da.pos s) (da.apart s)]
    cases s <;> simp [cut] <;> omega

theorem realize_menu (pr : PrimeBlock p) (da : Directions p a) (h : Nat) (P : Profile)
    (m : Menu h P) : Exact 1 p a h P := by
  rcases m with rfl | ⟨k,pos,le,rfl|rfl|rfl⟩
  · refine ⟨.neg (.eqn .zero .zero),?_⟩
    funext s i
    apply propext
    simp [prof,Holds,sat,cut]
    omega
  · refine ⟨root (evenM p k) 0,?_⟩
    funext s i
    apply propext
    unfold prof
    rw [one_root p _ _ (even_pos pr k),diagonal pr (da.unit s)]
    simp [cut];omega
  · cases k with
    | zero => omega
    | succ j => exact realize_side pr da false j h le
  · cases k with
    | zero => omega
    | succ j => exact realize_side pr da true j h le

def liftE (i : Fin 2) : Expr 1 → Expr 2
  | .var _ => .var i
  | .zero => .zero
  | .mul u v => .mul (liftE i u) (liftE i v)
  | .lin r s u v => .lin r s (liftE i u) (liftE i v)

def liftB (i : Fin 2) : Body 1 → Body 2
  | .eqn u v => .eqn (liftE i u) (liftE i v)
  | .both u v => .both (liftB i u) (liftB i v)
  | .neg u => .neg (liftB i u)

theorem lift_eval (i : Fin 2) (v : Fin 2 → SixMatrix) (e : Expr 1) :
    eval v (liftE i e) = eval (fun _ => v i) e := by
  induction e <;> simp [eval,liftE, *]

theorem lift_sat (i : Fin 2) (v : Fin 2 → SixMatrix) (q : Body 1) :
    sat v (liftB i q) ↔ sat (fun _ => v i) q := by
  induction q <;> simp [sat,liftB,lift_eval, *]

theorem independent (p a : Int) (b : Nat) (q r : Body 1) :
    Holds p a b (.both (liftB 0 q) (liftB 1 r)) ↔ Holds p a b q ∧ Holds p a b r := by
  constructor
  · rintro ⟨v,hv,hq,hr⟩
    exact ⟨⟨_,fun _ => hv 0,(lift_sat 0 v q).mp hq⟩,
      ⟨_,fun _ => hv 1,(lift_sat 1 v r).mp hr⟩⟩
  rintro ⟨⟨v,hv,hq⟩,⟨w,hw,hr⟩⟩
  let t : Fin 2 → SixMatrix := fun i => if i = 0 then v 0 else w 0
  have eq0 : (fun _ : Fin 1 => t 0) = v := by funext i; rw [show i=0 by omega];rfl
  have eq1 : (fun _ : Fin 1 => t 1) = w := by funext i; rw [show i=0 by omega];rfl
  refine ⟨t,?_,(lift_sat 0 t q).mpr (eq0.symm ▸ hq),(lift_sat 1 t r).mpr (eq1.symm ▸ hr)⟩
  intro i
  unfold t
  split
  · exact hv 0
  · exact hw 0

theorem product (p : Int) (a : Bool → Int) (h : Nat) (P Q : Profile)
    (x : Exact 1 p a h P) (y : Exact 1 p a h Q) : Exact 2 p a h (meet P Q) := by
  obtain ⟨q,rfl⟩ := x
  obtain ⟨r,rfl⟩ := y
  refine ⟨.both (liftB 0 q) (liftB 1 r),?_⟩
  funext s i
  apply propext
  simp only [prof,meet,independent]
  grind
end Splitting.Actions.Witness
