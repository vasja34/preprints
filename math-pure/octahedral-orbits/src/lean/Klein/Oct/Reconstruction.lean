import Klein.Oct.Metric

/-! Recover the fourth matrix from three scalar products and the signed
volume of its three imaginary coordinates. -/
namespace Klein.Oct
open V
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def perp (a b : V) : V :=
  ⟨0,a.j*b.k-a.k*b.j,a.k*b.i-a.i*b.k,a.i*b.j-a.j*b.i⟩
def vecDot (a b : V) : F := a.i*b.i+a.j*b.j+a.k*b.k
def plane (a b : V) : F := (perp a b).N

/-- t,u,v are the dot products with E,a,b. D is four times
the squared scalar triple product of the imaginary components. -/
def D (a b : V) (n t u v : F) : F :=
  let p := 2*u-a.r*t
  let q := 2*v-b.r*t
  (4*n-t*t) * plane a b -
    (vecDot b b*p*p + vecDot a a*q*q - 2*vecDot a b*p*q)

def vol (a b c : V) : F := 2*(perp a b).dot c

def recover (a b : V) (t u v s : F) : V :=
  let p := 2*u-a.r*t
  let q := 2*v-b.r*t
  let A := vecDot b b*p - vecDot a b*q
  let B := vecDot a a*q - vecDot a b*p
  let m := perp a b
  ⟨plane a b*t,A*a.i+B*b.i+s*m.i,A*a.j+B*b.j+s*m.j,A*a.k+B*b.k+s*m.k⟩

theorem recovers (a b c : V) :
    recover a b (E.dot c) (a.dot c) (b.dot c) (vol a b c) = sc (2*plane a b) c := by
  ext <;> simp only [recover,vol,vecDot,plane,perp,N,dot,E,sc] <;> ring

theorem discriminant (a b c : V) :
    D a b c.N (E.dot c) (a.dot c) (b.dot c) = (vol a b c)^2 := by
  simp only [D,vol,vecDot,plane,perp,N,dot,E]
  ring

def tiny (u x : F) : Bool :=
  (x == 0) || (x == u) || (x == -u) || (x == 2*u) || (x == -(2*u))

def small (u : F) (c : V) : Bool :=
  tiny u c.r && tiny u c.i && tiny u c.j && tiny u c.k

def entries : Fin 5 → F := ![0,1,-1,2,-2]

theorem tiny_down {u x : F} (hu : u ≠ 0) (h : tiny u (u*x) = true) :
    ∃ i, x = entries i := by
  simp only [tiny,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (((h|h)|h)|h)|h
  · exact ⟨0, (mul_eq_zero.mp h).resolve_left hu⟩
  · exact ⟨1,mul_left_cancel₀ hu (by change u*x = u*1; rw [mul_one,h])⟩
  · exact ⟨2,mul_left_cancel₀ hu (by change u*x = u*(-1); rw [h]; ring)⟩
  · exact ⟨3,mul_left_cancel₀ hu (by change u*x = u*2; rw [h]; ring)⟩
  · exact ⟨4,mul_left_cancel₀ hu (by change u*x = u*(-2); rw [h]; ring)⟩

def onList (c : V) : Bool := (List.finRange 24).any fun i => same c (root i)
def standard (u : F) : Prop := u = 4 ∨ u = 8
instance (u : F) : Decidable (standard u) := by unfold standard; infer_instance

theorem onList_iff {g : G} {c : V} (r : Rep g c) : onList c = true ↔ g ∈ H := by
  rw [onList,List.any_eq_true]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,((same_iff r (rep_el i)).mp hi).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,List.mem_finRange _,(same_iff r (rep_el i)).mpr rfl⟩

theorem small_mem {g : G} {c : V} {u : F} (hu : u ≠ 0) (r : Rep g c)
    (hn : standard c.N) (h : small u (sc u c) = true) : g ∈ H := by
  have test : allI (fun i => allI (fun j => allI (fun k => allI (fun l =>
    let w : V := ⟨entries i,entries j,entries k,entries l⟩
    decide (standard w.N → onList w = true))))) = true := by decide +kernel
  apply (onList_iff r).mp
  rcases c with ⟨x,y,z,w⟩
  simp only [small,sc,Bool.and_eq_true] at h
  obtain ⟨i,rfl⟩ := tiny_down hu h.1.1.1
  obtain ⟨j,rfl⟩ := tiny_down hu h.1.1.2
  obtain ⟨k,rfl⟩ := tiny_down hu h.1.2
  obtain ⟨l,rfl⟩ := tiny_down hu h.2
  exact of_decide_eq_true (all_iff.mp (all_iff.mp (all_iff.mp (all_iff.mp test i) j) k) l) hn

end Klein.Oct
