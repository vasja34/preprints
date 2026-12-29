module

public import FlagResolution.Grow
public import FlagResolution.Marks

/-! # Converting path weights to probabilities on triples of flags -/

@[expose] public section
noncomputable section
namespace FlagResolution.Build
open Finset Scores

variable {q t : ℕ → ℝ} {v : ℕ → ℝ} {n : ℕ}
namespace Path
variable (K : Type) [Field K] (z : Path n)

def sample (v : ℕ → ℝ) := Poly.draw K (d := 2*z.k 0) (Nat.mul_pos (by decide) z.pos) (paired (z.marks v))

theorem dimension (v : ℕ → ℝ) : (z.sample K v).dim = z.dim := Poly.draw_dim _ _ _

theorem positive_read (g : Mesh v n) (i : ℕ) (hi : i ≤ n) :
    (z.sample K v).read (.C (v i)) = (z.k i:ℝ)/z.dim := by
  rw [sample,Poly.read,clipped]
  exact (z.fractions g i hi).1

theorem single (g : Mesh v n) (i : ℕ) (hi : i ≤ n) :
    (z.sample K v).read (.A (-v i)) = 1-(z.k i:ℝ)/z.dim ∧
    (z.sample K v).read (.B (-v i)) = 1-(z.k i:ℝ)/z.dim := by
  simp only [sample,Poly.read,clipped,(z.fractions g i hi).2,and_self]

theorem opposite (g : Mesh v n) (i : ℕ) (hi : i ≤ n) :
    (z.sample K v).read (.CA (v i) (-v i)) = 0 ∧
    (z.sample K v).read (.CB (v i) (-v i)) = 0 := by
  simp only [sample,Poly.read,clipped,(z.fractions g i hi).1,(z.fractions g i hi).2]
  constructor <;> exact max_eq_right (by linarith)

theorem central (g : Mesh v n) : (z.sample K v).read (.AB 0 0) = 0 := by
  have e := (z.fractions g 0 (Nat.zero_le _)).1
  rw [g.start] at e
  simp only [sample,Poly.read,clipped,e]
  have p : (0:ℝ) < z.k 0 := by exact_mod_cast z.pos
  apply max_eq_right
  unfold dim
  push_cast
  field_simp
  linarith

theorem payment (g : Mesh v n) (i : ℕ) (hi : i < n) :
    (z.sample K v).read (Ladder.corner (v i) (v (i+1))) =
      due (z.k i) (z.k (i+1))/z.dim := by
  have p : (0:ℝ) < z.dim := by exact_mod_cast z.positive
  rw [sample,Poly.read,Ladder.corner,clipped,(z.fractions g i hi.le).1,
    (z.fractions g (i+1) hi).2,due,
    div_eq_mul_inv (max _ _),max_mul_of_nonneg _ _ (inv_nonneg.mpr p.le),zero_mul]
  congr 1
  ring

end Path

namespace Pack
variable (p : Pack q t n) (half : q 0 = 1/2)

def prob (i : p.ι) := p.mass i * (p.path i).dim

theorem total (h : q 0 = 1/2) : ∑ i, p.prob i = 1 := by
  calc
    _ = 2 * ∑ i, p.mass i * (p.path i).k 0 := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      unfold prob Path.dim
      push_cast
      ring
    _ = 1 := by rw [p.height _ (Nat.zero_le _),h]; norm_num

def weights (h : q 0 = 1/2) : Mix.Mass p.ι where
  value := p.prob
  pos i := mul_nonneg (p.nn i) (Nat.cast_nonneg _)
  total := (p.total h) ▸ hasSum_fintype p.prob

theorem fold (f : Path n → ℝ) :
    ∑ i, p.prob i * (f (p.path i)/(p.path i).dim) = ∑ i, p.mass i * f (p.path i) := by
  apply sum_congr rfl
  intro i _
  have d : (0:ℝ) < (p.path i).dim := by exact_mod_cast (p.path i).positive
  rw [prob,mul_assoc,mul_div_cancel₀ _ d.ne']

variable (K : Type) [Field K]
instance events : MeasurableSpace p.ι := ⊤
instance measurable : MeasurableSingletonClass p.ι := ⟨fun _ => trivial⟩

def model (h : q 0 = 1/2) (v : ℕ → ℝ) : Law :=
  Mix.law (p.weights h) fun i => (p.path i).sample K v

theorem actual (h : q 0 = 1/2) (v : ℕ → ℝ) (i : Query) :
    (p.model K h v).mean i = ∑ j, p.prob j * ((p.path j).sample K v).read i :=
  Mix.mean _ (hasSum_fintype _)

theorem bounded (h : q 0 = 1/2) (v : ℕ → ℝ) :
    (p.model K h v).capped (2^(n+1)) := by
  exact MeasureTheory.ae_of_all _ fun i => by
    change ((p.path i).sample K v).dim ≤ _
    rw [Path.dimension]
    exact (p.path i).bounded

end Pack
end FlagResolution.Build
