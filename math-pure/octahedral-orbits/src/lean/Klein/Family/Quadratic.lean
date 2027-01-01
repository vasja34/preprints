import Klein.Family.Lower
import Mathlib.NumberTheory.Zsqrtd.Basic

/-! Certificates over an integral quadratic ring. Soundness holds under
every specialization to the prime field, including both choices of sign. -/
namespace Klein.Family
open Q
variable {d : ℤ}
abbrev Z (d : ℤ) := Zsqrtd d
abbrev W (d : ℤ) := Q (Z d)

def zroot (d : ℤ) (i : I) : W d :=
  let a := root i
  ⟨a.r,a.i,a.j,a.k⟩

def zpick (a b : W d) : Z d :=
  if a.r ≠ 0 then b.r else if a.i ≠ 0 then b.i else if a.j ≠ 0 then b.j else b.k

def zmatch (a b : W d) : Bool :=
  smooth (zpick b b).norm && smooth (zpick b a).norm &&
  (sc (zpick b b) a == sc (zpick b a) b)

def zminors (a b : W d) : List (Z d) :=
  [a.r*b.i-a.i*b.r,a.r*b.j-a.j*b.r,a.r*b.k-a.k*b.r,
   a.i*b.j-a.j*b.i,a.i*b.k-a.k*b.i,a.j*b.k-a.k*b.j]

def zapart (a b : W d) : Bool :=
  smooth (gcdList ((zminors a b).map Zsqrtd.norm))

def zin (v : W d) := (List.finRange 24).any fun j => zmatch v (zroot d j)
def zout (v : W d) := allI fun j => zapart v (zroot d j)

variable {p : ℕ} [Fact p.Prime] (φ : Z d →+* F p)

def ev (a : W d) : V p := ⟨φ a.r,φ a.i,φ a.j,φ a.k⟩

@[simp] theorem ev_N (a : W d) : (ev φ a).N = φ a.N := by simp [ev,N,dot]
@[simp] theorem ev_prod (a b : W d) :
    (ev φ a).prod (ev φ b) = ev φ (a.prod b) := by ext <;> simp [prod,ev]
@[simp] theorem ev_sc (a : W d) (t : Z d) :
    sc (φ t) (ev φ a) = ev φ (sc t a) := by ext <;> simp [sc,ev]
@[simp] theorem ev_cj (a : W d) :
    (ev φ a).cj = ev φ a.cj := by ext <;> simp [cj,ev]
@[simp] theorem ev_root (i : I) :
    ev φ (zroot d i) = red p (root i) := by ext <;> simp [zroot,ev,red]

theorem norm_zero_eval {n : Z d} (h : φ n = 0) : (n.norm : F p) = 0 := by
  simpa [h] using congrArg φ (Zsqrtd.norm_eq_mul_conj n)

variable [Large p] {a b : W d} {g h : G p}

theorem eval_nonzero {n : Z d} (hs : smooth n.norm = true) : φ n ≠ 0 :=
  fun e => smooth_ne hs (norm_zero_eval φ e)

theorem zmatched (ra : Rep g (ev φ a)) (rb : Rep h (ev φ b))
    (ok : zmatch a b = true) : g = h := by
  simp only [zmatch,Bool.and_eq_true,beq_iff_eq] at ok
  have e := ra.scale (eval_nonzero φ ok.1.1)
  have f := rb.scale (eval_nonzero φ ok.1.2)
  rw [ev_sc,ok.2] at e
  rw [ev_sc] at f
  exact e.unique f

theorem zdifferent (ra : Rep g (ev φ a)) (rb : Rep h (ev φ b))
    (ok : zapart a b = true) : g ≠ h := by
  rintro rfl
  obtain ⟨t,_,e⟩ := ra.rescale rb
  have m := congrArg Q.r e
  have n := congrArg Q.i e
  have o := congrArg Q.j e
  have z := congrArg Q.k e
  simp only [ev,sc] at m n o z
  apply smooth_ne (p:=p) ok
  apply cast_gcd_zero
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  apply norm_zero_eval φ
  simp only [zminors,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [map_sub,map_mul,m,n,o,z] <;> ring

theorem rep_zroot (i : I) : Rep (el p i) (ev φ (zroot d i)) := by
  rw [ev_root]
  exact rep_el _

theorem zin_mem (r : Rep g (ev φ a)) (ok : zin a = true) : g ∈ H p := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp ok
  exact ⟨i,(zmatched φ r (rep_zroot φ i) hi).symm⟩

theorem zout_not (r : Rep g (ev φ a)) (ok : zout a = true) : g ∉ H p := by
  rintro ⟨i,rfl⟩
  exact zdifferent φ r (rep_zroot φ i) (all_iff.mp ok i) rfl

theorem rep_exists (a : W d) (h : smooth a.N.norm = true) : ∃ g : G p, Rep g (ev φ a) := by
  have hn : (ev φ a).N ≠ 0 := by rw [ev_N]; exact eval_nonzero φ h
  exact ⟨_,rep_project _ hn⟩
end Klein.Family
