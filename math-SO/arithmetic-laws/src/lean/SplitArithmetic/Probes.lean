import SplitArithmetic.FiniteAnswers

/-! Simultaneous tests use the same action on all j coordinates.
In contrast a commutator combines two separately chosen actions. -/
namespace SplitArithmetic

def stable {j : ℕ} (M : AddSubgroup (Fin j → Plane)) (m : ℕ) :=
  ∀ T, permitted m T → ∀ x ∈ M, (fun i => act T (x i)) ∈ M

theorem stable_pull {j m n q : ℕ} (M : AddSubgroup (Fin j → Plane))
    (h : ∀ y : Fin j → Plane, (q:ℤ) • y ∈ M) (f : simulates n m q)
    (g : stable M m) : stable M n := by
  intro T t x u
  obtain ⟨S,s,a⟩ := f T t
  choose w hw using a
  have e : (fun i => act T (x i)) = (fun i => act S (x i)) - (q:ℤ) • (fun i => w (x i)) := by
    funext i
    rw [Pi.sub_apply,Pi.smul_apply,hw,add_sub_cancel_right]
  rw [e]
  exact M.sub_mem (g S s x u) (h _)

theorem stable_match {m n R : ℕ} (a : answers m n R) {j q : ℕ} (r : q ∣ R)
    (M : AddSubgroup (Fin j → Plane)) (h : ∀ y : Fin j → Plane, (q:ℤ) • y ∈ M) :
    stable M n ↔ stable M m :=
  ⟨stable_pull M h (a.2 q r).1,stable_pull M h (a.2 q r).2⟩

def bracket (A B : Op) : Op :=
  let X := compose A B
  let Y := compose B A
  ⟨X.a-Y.a,X.b-Y.b,X.c-Y.c,X.d-Y.d⟩

theorem bracket_trace (A B : Op) : trace (bracket A B) = 0 := by
  simp only [bracket,trace,compose]
  ring

theorem bracket_det {m : ℤ} {A B : Op} (p : permitted m A) (q : permitted m B) :
    m ∣ det (bracket A B) := by
  have f : m ∣ (bracket A B).a := by
    change m ∣ A.a*B.a+A.b*B.c-(B.a*A.a+B.b*A.c)
    rw [mul_comm B.a,add_sub_add_left_eq_sub]
    exact dvd_sub (dvd_mul_of_dvd_right q _) (dvd_mul_of_dvd_right p _)
  have g : m ∣ (bracket A B).c :=
    dvd_sub (dvd_add (dvd_mul_of_dvd_left p _) (dvd_mul_of_dvd_right q _))
      (dvd_add (dvd_mul_of_dvd_left q _) (dvd_mul_of_dvd_right p _))
  exact dvd_sub (dvd_mul_of_dvd_left f _) (dvd_mul_of_dvd_right g _)

theorem bracket_question (m d : ℤ) :
    (∃ A B, permitted m A ∧ permitted m B ∧
      compose (bracket A B) (bracket A B) = scalar (-d)) ↔ m ∣ d := by
  constructor
  · rintro ⟨A,B,p,q,e⟩
    rw [cayley,bracket_trace] at e
    have h : -det (bracket A B)+0*(bracket A B).a = -d := congrArg Op.a e
    rw [zero_mul,add_zero,neg_inj] at h
    exact h ▸ bracket_det p q
  intro g
  refine ⟨⟨1,0,0,0⟩,⟨0,1,d,0⟩,dvd_zero _,g,?_⟩
  apply op_ext <;> simp [compose,bracket,scalar]

end SplitArithmetic
