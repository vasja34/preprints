module

public import FlagResolution.LawOfPaths
public import FlagResolution.Gaussian

/-! # Attainment for each Gaussian ladder by a finite mixture -/

@[expose] public section
noncomputable section
namespace FlagResolution.Build
open Finset Ladder

variable {n : ℕ} {v : ℕ → ℝ}

def qv (v : ℕ → ℝ) (j : ℕ) := Q (v j)
def tv (v : ℕ → ℝ) (j : ℕ) := cost Q (v j) (v (j+1))

theorem positive_cost {x y : ℝ} (x0 : 0 ≤ x) (h : x < y) : 0 < cost Q x y := by
  have t := diff_strict x0 h (sub_pos.mpr h)
  rw [show x+(y-x)=y by ring,show y+(y-x)=2*y-x by ring] at t
  unfold cost
  linarith

theorem admissible (g : Mesh v n) : Data (qv v) (tv v) n where
  pos _ _ := gaussian_pos _
  nn i hi := (positive_cost (g.nn hi.le) (g.inc _ hi)).le
  lo i _ := le_add_of_nonneg_right (gaussian_nn _)
  hi i hi := by
    have h := g.inc i hi
    have e := gaussian_strict (by linarith : v (i+1) < 2*v (i+1)-v i)
    unfold tv qv cost
    linarith

theorem half (g : Mesh v n) : qv v 0 = 1/2 := by rw [qv,g.start,gaussian_half]

namespace Pack
variable (p : Pack (qv v) (tv v) n) (K : Type) [Field K] (g : Mesh v n)
include p g

omit g in
theorem total_mass :
    ∑ j, p.mass j = bill Q v n := by
  have e (j : p.ι) : p.mass j = p.mass j *
      ((∑ i ∈ range n, due ((p.path j).k i) ((p.path j).k (i+1))) + (p.path j).k n) := by
    rw [(p.path j).unit,mul_one]
  conv_lhs => arg 2; ext j; rw [e j,mul_add,mul_sum]
  rw [sum_add_distrib,sum_comm,p.height _ le_rfl]
  exact congrArg (· + qv v n) (sum_congr rfl fun i hi => p.paid i (mem_range.mp hi))

theorem inverse : (p.model K (half g) v).invDim = bill Q v n := by
  apply Mix.inverse
  simp_rw [Path.dimension]
  have u := hasSum_fintype (fun j => p.prob j * (1/(p.path j).dim))
  rw [p.fold (fun _ => 1)] at u
  simpa only [mul_one,p.total_mass] using! u

theorem recover {i : Query} (hi : i ∈ tests v n) :
    (p.model K (half g) v).mean i = flat Q i := by
  rw [p.actual]
  rcases Set.mem_insert_iff.mp hi with rfl | t
  · simp [Path.central _ _ g,flat,pair]
  rcases t with e | ⟨i,h,rfl⟩
  · simp only [Set.mem_iUnion,panel,Set.mem_insert_iff,Set.mem_singleton_iff] at e
    obtain ⟨i,b,l⟩ := e
    have u := Nat.le_of_lt_succ (mem_range.mp b)
    have a : ∑ j, p.prob j * ((p.path j).k i/(p.path j).dim:ℝ) = Q (v i) :=
      (p.fold (fun z => (z.k i:ℝ))).trans (p.height i u)
    have c : ∑ j, p.prob j * (1-((p.path j).k i/(p.path j).dim:ℝ)) = 1-Q (v i) := by
      simp only [mul_sub,mul_one,sum_sub_distrib,p.total (half g),a]
    rcases l with rfl | rfl | rfl | rfl | rfl
    · simp_rw [fun j => (p.path j).positive_read K g i u]
      exact a
    · simp_rw [fun j => ((p.path j).single K g i u).1,flat,gaussian_neg]
      exact c
    · simp_rw [fun j => ((p.path j).single K g i u).2,flat,gaussian_neg]
      exact c
    · simp [fun j => ((p.path j).opposite K g i u).1,flat,pair]
    · simp [fun j => ((p.path j).opposite K g i u).2,flat,pair]
  simp_rw [fun j => (p.path j).payment K g i h,corner_value gaussian_neg (g.nn h.le) (g.inc i h)]
  exact (p.fold (fun z => due (z.k i) (z.k (i+1)))).trans (p.paid i h)

end Pack

def fits (v : ℕ → ℝ) (n : ℕ) (P : Law) := ∀ i ∈ tests v n, P.mean i = flat Q i

theorem attained (g : Mesh v n) (K : Type) [Field K] :
    ∃ P : Law, fits v n P ∧ P.invDim = bill Q v n ∧ P.capped (2^(n+1)) ∧
      Finite P.Ω ∧ ∀ w, (P.run w).scalars = ⟨K,inferInstance⟩ := by
  let p := build n _ _ (admissible g)
  exact ⟨p.model K (half g) v,fun _ hi => p.recover K g hi,p.inverse K g,p.bounded _ _ _,
    inferInstanceAs (Finite p.ι),fun _ => rfl⟩

theorem maximum (g : Mesh v n) :
    IsGreatest {a : ℝ | ∃ P, fits v n P ∧ P.invDim = a} (bill Q v n) := by
  obtain ⟨p,e,t,_⟩ := attained g ℚ
  refine ⟨⟨p,e,t⟩,?_⟩
  rintro a ⟨P,ep,rfl⟩
  exact exact_bound g gaussian_neg ep

end FlagResolution.Build
