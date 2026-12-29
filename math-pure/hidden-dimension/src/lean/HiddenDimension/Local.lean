module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Hidden
abbrev Table := ℕ → ℕ → ℝ

def Vol (f : Table) (a b c d : ℕ) := f a c + f b d - f a d - f b c

def Increasing2 (f : Table) :=
  ∀ a b c d, a ≤ b → c ≤ d → 0 ≤ Vol f a b c d

theorem empty_rectangle {f : Table} (hf : Increasing2 f)
    {a b c d i j : ℕ} (left : a ≤ i) (right : i ≤ b)
    (bot : c ≤ j) (top : j ≤ d) (vanish : Vol f a b c d = 0) :
    f i j = f a j + f i c - f a c := by
  have t1 := hf a i c j left bot
  have t2 := hf a i j d left top
  have t3 := hf i b c j right bot
  have t4 := hf i b j d right top
  unfold Vol at *
  linarith

theorem copy_edge {f g : Table} (hf : Increasing2 f) (hg : Increasing2 g)
    {a b c d i : ℕ} (h1 : a ≤ i) (h2 : i ≤ b) (h3 : c ≤ d)
    (u : Vol f a b c d = 0) (ac : f a c = g a c) (bc : f b c = g b c)
    (ad : f a d = g a d) (bd : f b d = g b d) :
    f i c - g i c = f i d - g i d := by
  have v : Vol g a b c d = 0 := by unfold Vol at *; linarith
  have s := empty_rectangle hf h1 h2 h3 le_rfl u
  have t := empty_rectangle hg h1 h2 h3 le_rfl v
  linarith

/- Two overlapping rectangles in one subtraction stage. h is the
   perturbation on a 3 by 3 grid with the four corner entries pinned.
   Exact zero mass in both tables gives the two equalities below. -/
theorem center_shift (x y c out : ℝ)
    (side : y+c=0) (middle : x+c=out) : out = x-y := by linarith

theorem compare_gate (x y z w t : ℝ)
    (left : t=x-y) (right : t=z-w) (nonneg : 0≤t) :
    x-y=z-w ∧ y≤x ∧ w≤z := by
  constructor
  · linarith
  constructor <;> linarith

def readBits : List ℤ → ℤ → ℤ
  | [], b => b
  | e :: rest, b => readBits rest (2*b-e)

def feed (a : ℝ) : List ℤ → ℝ → ℝ
  | [], t => t
  | e :: rest, t => feed a rest (t - ((e:ℝ)*a-t))

theorem transfer (seed : ℝ) (digits : List ℤ) (b : ℤ) :
    feed seed digits ((b:ℝ)*seed) = (readBits digits b:ℝ)*seed := by
  induction digits generalizing b with
  | nil => rfl
  | cons e ds ih =>
    simp only [feed,readBits]
    rw [show (b:ℝ)*seed-((e:ℝ)*seed-(b:ℝ)*seed) =
           ((2*b-e:ℤ):ℝ)*seed by push_cast; ring]
    exact ih _

theorem pinned_seed (a : ℝ) (digits : List ℤ)
    (hu : (readBits digits 1:ℝ) ≠ 0) (endZero : feed a digits a = 0) : a = 0 := by
  have h := transfer a digits 1
  simp only [Int.cast_one, one_mul] at h
  exact (mul_eq_zero.mp (h.symm.trans endZero)).resolve_left hu

theorem scale_cancellation (n q z r : ℤ)
    (primitive : r = q*z + 1) (integral : q ∣ n*r) : q ∣ n := by
  rcases integral with ⟨k,hk⟩
  refine ⟨k-n*z, ?_⟩
  rw [primitive] at hk
  linarith

theorem counted35 (k a b c d e f g h : ℤ)
    (h0 : a=0) (h1 : h=k)
    (e1 : c-b=b-a) (e2 : d-c=b-a)
    (e3 : f-e=e-d) (e4 : g-f=f-d) (e5 : h-g=e-d) :
    k=3*b+5*(e-d) := by linarith

theorem nodes (c h p : ℕ) (le1 : c≤h) (le2 : h≤2*p) (le3 : c≤p) :
    h-c ≤ c+2*(p-c) := by omega


theorem two_small_impossible (W x y z t : ℝ)
    (hx : x < W) (ht : W < t) (hy : y<t) (hz : z<t)
    (sum : x+t=y+z) : max W y + max W z < W+t := by
  rcases le_total W y with a|a
  · rw [max_eq_right a]
    rcases le_total W z with b|b
    · rw [max_eq_right b]; linarith
    · rw [max_eq_left b]; linarith
  · rw [max_eq_left a]
    rcases le_total W z with b|b
    · rw [max_eq_right b]; linarith
    · rw [max_eq_left b]; linarith

theorem conflict (u v w : ℝ)
    (total : u + v + w = 1) (mean : v + 2*w = 1) :
    (v + 4*w/3) + (4*w/3)/2 = 1 ∧ u=w := by
  constructor <;> linarith

end Hidden
