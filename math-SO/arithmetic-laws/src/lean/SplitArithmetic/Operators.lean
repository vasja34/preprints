import SplitArithmetic.Charts

/-! The ordered basis is (right, up) = (−w, e). Operations and vectors
are separate types, even when an evaluation later identifies them. -/
namespace SplitArithmetic

structure Op where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def act (T : Op) (v : Plane) : Plane := (T.a*v.1+T.b*v.2, T.c*v.1+T.d*v.2)

def compose (A B : Op) : Op :=
  ⟨A.a*B.a + A.b*B.c, A.a*B.b + A.b*B.d, A.c*B.a + A.d*B.c, A.c*B.b + A.d*B.d⟩

def mix (T : Op) (r s : ℤ) : Op := ⟨r+s*T.a, s*T.b, s*T.c, r+s*T.d⟩
def scalar (k : ℤ) : Op := ⟨k,0,0,k⟩
def trace (T : Op) := T.a+T.d
def det (T : Op) := T.a*T.d-T.b*T.c
def delta (T : Op) := 4*det T-(trace T)^2
def permitted (m : ℤ) (T : Op) := m ∣ T.c
def wedge (v w : Plane) := v.1*w.2 - w.1*v.2

theorem op_ext {S T : Op} (a : S.a = T.a) (b : S.b = T.b)
    (c : S.c = T.c) (d : S.d = T.d) : S = T := by
  cases S; cases T
  simp_all

theorem act_up (T : Op) : act T up = (T.b,T.d) := by simp [act, up]

theorem act_right (T : Op) : act T right = (T.a,T.c) := by simp [act, right]

theorem act_west (T : Op) : act T west = (-T.a,-T.c) := by simp [act, west]

theorem act_add (T : Op) (v w : Plane) : act T (v+w) = act T v + act T w := by
  ext <;> simp [act] <;> ring

theorem act_scale (T : Op) (n : ℤ) (v : Plane) : act T (n • v) = n • act T v := by
  ext <;> simp [act] <;> ring

theorem act_compose (S T : Op) (v : Plane) :
    act (compose S T) v = act S (act T v) := by
  ext <;> simp [act, compose] <;> ring

theorem act_scalar (r : ℤ) (v : Plane) : act (scalar r) v = r • v := by
  ext <;> simp [act, scalar]

theorem act_mix (T : Op) (r s : ℤ) (v : Plane) :
    act (mix T r s) v = r • v + s • act T v := by
  ext <;> simp [act, mix] <;> ring

theorem distinguish {S T : Op} (h : ∀ v, act S v = act T v) : S = T := by
  have p := h right
  have q := h up
  simp only [act_right, Prod.mk.injEq] at p
  simp only [act_up, Prod.mk.injEq] at q
  exact op_ext p.1 q.1 p.2 q.2

theorem act_surfaces (T : Op) (x y : Plane) :
    wedge (act T x) (act T y) = det T * wedge x y := by
  simp only [act, wedge, det]
  ring

theorem det_compose (S T : Op) : det (compose S T) = det S * det T := by
  simp only [det, compose]
  ring

theorem trace_exchange (S T : Op) : trace (compose S T) = trace (compose T S) := by
  simp only [trace, compose]
  ring

theorem det_identity (T : Op) (r s : ℤ) :
    det (mix T r s) = r^2 + (trace T)*r*s + (det T)*s^2 := by
  simp only [det, mix, trace]
  ring

theorem act_on_line (T : Op) (m : ℤ) :
    (∀ x, level m x → level m (act T x)) ↔ permitted m T := by
  constructor
  · intro g
    have a := g right (dvd_zero _)
    rw [act_right] at a
    exact a
  · intro h x g
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

theorem mix_closed {T : Op} {m : ℤ} (h : permitted m T) (r s : ℤ) :
    permitted m (mix T r s) := dvd_mul_of_dvd_right h _

theorem compose_closed {S T : Op} {m : ℤ} (a : permitted m S) (b : permitted m T) :
    permitted m (compose S T) := dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_right b _)

theorem from_images (f : Plane → Plane) (a : ∀ x y, f (x+y) = f x + f y) (v : Plane) :
    f v = v.1 • f right + v.2 • f up := by
  let F : Plane →+ Plane := ⟨⟨f, add_left_cancel
    (show f 0 + f 0 = f 0 + 0 by rw [← a, zero_add, add_zero])⟩, a⟩
  have g : v.1 • right + v.2 • up = v := by ext <;> simp [right, up]
  exact (congrArg F g.symm).trans (by rw [map_add, map_zsmul, map_zsmul]; rfl)

theorem additive_matrix (f : Plane → Plane) (a : ∀ x y, f (x+y) = f x + f y) :
    ∃! T : Op, f = act T := by
  let A : Op := ⟨(f right).1, (f up).1, (f right).2, (f up).2⟩
  have e : f = act A := by
    funext x
    rw [from_images f a x]
    ext <;> simp [A, act, mul_comm]
  exact ⟨A, e, fun T g => distinguish (congrFun (g.symm.trans e))⟩

end SplitArithmetic
