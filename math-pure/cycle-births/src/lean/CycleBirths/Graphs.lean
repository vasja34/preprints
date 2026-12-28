module

public import CycleBirths.Pairs

@[expose] public section
noncomputable section
namespace CycleBirths

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

theorem equal_copies (u v : L) (h : u ≤ v) (e : val u = val v) : u = v := by
  by_contra hn
  exact (strict (lt_of_le_of_ne h hn)).ne e

theorem graph_kernel (h b a r : ℝ) (balance : b = a-r) (y : ℝ) :
    h*a-y = h*b + (h*r-y) := by rw [balance]; ring

theorem first_projection (k b y z : ℝ) :
    k*b + y - ((k-1)*b + z) = b+(y-z) := by ring

theorem duplicated_edge (k s r f : ℝ) :
    k*(s+f) - (r+k*f) = k*s - r := by ring

theorem three_pieces (U V T H : L) (hu : U ≤ H) (hv : V ≤ H) (ht : T ≤ H) :
    val U + val V + val T - 2 * val H ≤ val (U ⊓ V ⊓ T) := by
  have h := strict.monotone (sup_le hu hv)
  have g := strict.monotone (sup_le (inf_le_left.trans hu : U ⊓ V ≤ H) ht)
  linarith [val_sup_add_val_inf U V, val_sup_add_val_inf (U ⊓ V) T]

theorem reflected_gap (q : ℝ) :
    max (3*(1-q)-1) 0 = max (2-3*q) 0 := by
  congr 1
  ring

theorem incidence_elimination (x y : ℤ) :
    ((x-y) = 0 ∧ x+y = 0) ↔ (x = y ∧ 2*y = 0) := by omega

theorem incidence_residue (x y p : ℤ) :
    p ∣ x-y ∧ p ∣ x+y ↔ p ∣ x-y ∧ p ∣ 2*y := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a, by convert dvd_sub b a using 1; ring⟩
  · rintro ⟨a,b⟩
    exact ⟨a, by convert dvd_add a b using 1; ring⟩

theorem binary_step (x t n d : ℤ) (hx : x = n*t) :
    2*x + d*t = (2*n+d)*t := by rw [hx]; ring

theorem binary_size (edges digits ones : ℕ) (budget : ones ≤ digits)
    (count : edges = 2 + 6*digits + 4*ones) : edges ≤ 2+10*digits := by omega

theorem sparse_estimate (H hy incid P : ℝ) (h : hy ≤ H)
    (hi : incid ≤ H/2) (b : P ≤ H+hy+incid) : P ≤ 5/2*H := by linarith

theorem dense_average (r g B : ℝ) (hn : 0 < r+g) :
    (r*(B+2)+2*g)/(r+g) = 2+r/(r+g)*B := by
  field_simp
  ring

end CycleBirths
