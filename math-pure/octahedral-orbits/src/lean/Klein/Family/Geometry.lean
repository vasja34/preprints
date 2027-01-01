import Klein.Family.Metric

namespace Klein.Family
open Q
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {R : Type} [CommRing R]

def perp (a b : Q R) : Q R :=
  ⟨0,a.j*b.k-a.k*b.j,a.k*b.i-a.i*b.k,a.i*b.j-a.j*b.i⟩
def vecDot (a b : Q R) : R := a.i*b.i+a.j*b.j+a.k*b.k
def plane (a b : Q R) : R := (perp a b).N

/-- t,u,v are the dot products with E,a,b. D is four times
the squared scalar triple product of the imaginary components. -/
def D (a b : Q R) (n t u v : R) : R :=
  let p := 2*u-a.r*t
  let q := 2*v-b.r*t
  (4*n-t*t) * plane a b -
    (vecDot b b*p*p + vecDot a a*q*q - 2*vecDot a b*p*q)

def vol (a b c : Q R) : R := 2*(perp a b).dot c

def recover (a b : Q R) (t u v s : R) : Q R :=
  let p := 2*u-a.r*t
  let q := 2*v-b.r*t
  let A := vecDot b b*p - vecDot a b*q
  let B := vecDot a a*q - vecDot a b*p
  let m := perp a b
  ⟨plane a b*t,A*a.i+B*b.i+s*m.i,A*a.j+B*b.j+s*m.j,A*a.k+B*b.k+s*m.k⟩

theorem recovers (a b c : Q R) :
    recover a b ((E : Q R).dot c) (a.dot c) (b.dot c) (vol a b c) = sc (2*plane a b) c := by
  ext <;> simp only [recover,vol,vecDot,plane,perp,N,dot,E,sc] <;> ring

theorem discriminant (a b c : Q R) :
    D a b c.N ((E : Q R).dot c) (a.dot c) (b.dot c) = (vol a b c)^2 := by
  simp only [D,vol,vecDot,plane,perp,N,dot,E]
  ring


variable {p : ℕ} [Fact p.Prime]
theorem cast_plane (a b : Q ℤ) : plane (red p a) (red p b) = (plane a b : ℤ) := by
  simp [plane,perp,N,dot,red]
theorem cast_D (a b : Q ℤ) (n t u v : ℤ) :
    D (red p a) (red p b) (n : F p) t u v = (D a b n t u v : ℤ) := by
  simp only [D,cast_plane]
  simp [vecDot,red]
theorem cast_recover (a b : Q ℤ) (t u v s : ℤ) :
    recover (red p a) (red p b) t u v s = red p (recover a b t u v s) := by
  ext <;> simp only [recover,cast_plane] <;> simp [red,perp,vecDot]

def tiny (u x : ℤ) : Bool :=
  (x == 0) || (x == u) || (x == -u) || (x == 2*u) || (x == -(2*u))

def small (u : ℤ) (c : Q ℤ) : Bool :=
  tiny u c.r && tiny u c.i && tiny u c.j && tiny u c.k
def entries : Fin 5 → ℤ := ![0,1,-1,2,-2]
def std (n : ℤ) : Prop := n = 4 ∨ n = 8
instance (n : ℤ) : Decidable (std n) := by unfold std; infer_instance

theorem tiny_down {u x : ℤ} {y : F p} (hu : (u : F p) ≠ 0) (h : tiny u x = true)
    (e : (u : F p)*y = x) : ∃ i, y = (entries i : F p) := by
  simp only [tiny,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (((rfl|rfl)|rfl)|rfl)|rfl
  · exact ⟨0,mul_left_cancel₀ hu (by rw [e]; simp [entries])⟩
  · exact ⟨1,mul_left_cancel₀ hu (by rw [e]; simp [entries])⟩
  · exact ⟨2,mul_left_cancel₀ hu (by rw [e]; simp [entries])⟩
  · exact ⟨3,mul_left_cancel₀ hu (by rw [e]; simp [entries,mul_comm])⟩
  · exact ⟨4,mul_left_cancel₀ hu (by rw [e]; simp [entries,mul_comm])⟩

def onList (c : Q ℤ) : Bool := (List.finRange 24).any fun i => matchLine c (root i)

theorem entry_table (i j k l : Fin 5) (n : ℤ) (hn : std n) :
    let w : Q ℤ := ⟨entries i,entries j,entries k,entries l⟩
    smooth (w.N - n) = true ∨ onList w = true := by
  have t : allI (fun i => allI (fun j => allI (fun k => allI (fun l =>
    let w : Q ℤ := ⟨entries i,entries j,entries k,entries l⟩
    (smooth (w.N-4) || onList w) && (smooth (w.N-8) || onList w))))) = true := by
      decide +kernel
  have v := all_iff.mp (all_iff.mp (all_iff.mp (all_iff.mp t i) j) k) l
  simp only [Bool.and_eq_true,Bool.or_eq_true] at v
  rcases hn with rfl|rfl
  · exact v.1
  · exact v.2

theorem small_mem [Large p] {g : G p} {c : V p} {u n : ℤ} {w : Q ℤ}
    (hu : smooth u = true) (r : Rep g c) (hn : std n) (cn : c.N = (n : F p))
    (e : sc (u : F p) c = red p w) (h : small u w = true) : g ∈ H p := by
  have nu := smooth_ne (p:=p) hu
  simp only [small,Bool.and_eq_true] at h
  have m := congrArg Q.r e
  have f := congrArg Q.i e
  have v := congrArg Q.j e
  have b := congrArg Q.k e
  simp only [red,sc] at m f v b
  obtain ⟨i,hi⟩ := tiny_down nu h.1.1.1 m
  obtain ⟨j,hj⟩ := tiny_down nu h.1.1.2 f
  obtain ⟨k,hk⟩ := tiny_down nu h.1.2 v
  obtain ⟨l,hl⟩ := tiny_down nu h.2 b
  let a : Q ℤ := ⟨entries i,entries j,entries k,entries l⟩
  have ca : c = red p a := Q.ext hi hj hk hl
  rw [ca] at r cn
  rw [red_N] at cn
  rcases entry_table i j k l n hn with z|z
  · have d := smooth_ne (p:=p) z
    exact False.elim (d (by rw [Int.cast_sub]; exact sub_eq_zero.mpr cn))
  · obtain ⟨q,_,hq⟩ := List.any_eq_true.mp z
    exact ⟨q,(matched r (rep_el q) hq).symm⟩
end Klein.Family
