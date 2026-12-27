module

public import FieldView.Inverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-! A finite list of integer delays for the nonzero Smith directions.
The map-to-list reduction is the arithmetic input in the paper. All steps
afterwards count the directions, including repeated valuations. -/
namespace FieldView
noncomputable section
open Finset

variable {ι : Type*}

def lost (S : Finset ι) (v : ι → ℕ) (h : ℕ) := ∑ i ∈ S, min h (v i)
def live (S : Finset ι) (v : ι → ℕ) (h : ℕ) := ∑ i ∈ S, (h - v i)
def sizeAt (S : Finset ι) (v : ι → ℕ) (h : ℕ) := (live S v h : ℝ)/h
def waiting (S : Finset ι) (v : ι → ℕ) (h : ℕ) :=
  (S.filter fun i => h ≤ v i).card

theorem partition_layers (S : Finset ι) (v : ι → ℕ) (h : ℕ) :
    lost S v h + live S v h = S.card*h := by
  unfold lost live
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ S, h := sum_congr rfl fun _ _ => by omega
    _ = S.card*h := by simp

theorem window_size (S : Finset ι) (v : ι → ℕ) {h : ℕ} (hh : 0 < h) :
    (h:ℝ) * ((S.card:ℝ) - sizeAt S v h) = (lost S v h:ℝ) := by
  have eq : (lost S v h:ℝ) + (live S v h:ℝ) = S.card * (h:ℝ) := by
    exact_mod_cast partition_layers S v h
  unfold sizeAt
  have hp : 0 < (h:ℝ) := by positivity
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith

theorem layer_count (S : Finset ι) (v : ι → ℕ) (h : ℕ) :
    lost S v (h+1) = lost S v h + waiting S v (h+1) := by
  unfold lost waiting
  rw [card_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> omega

theorem exact_delay (S : Finset ι) (v : ι → ℕ) (h : ℕ) :
    waiting S v h - waiting S v (h+1) = (S.filter fun i => v i = h).card := by
  have eq : waiting S v h =
      (S.filter fun i => v i = h).card + waiting S v (h+1) := by
    unfold waiting
    rw [card_filter,card_filter,card_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  omega

theorem stops (S : Finset ι) (v : ι → ℕ) {h j : ℕ}
    (zero : lost S v (h+1) = lost S v h) (hj : h ≤ j) : lost S v j = lost S v h := by
  have eq : waiting S v (h+1) = 0 := by have := layer_count S v h; omega
  have empty := card_eq_zero.mp eq
  unfold lost
  refine sum_congr rfl fun i hi => ?_
  have bad : ¬h+1 ≤ v i := fun x => by
    have mem : i ∈ S.filter (fun j => h+1 ≤ v j) := mem_filter.mpr ⟨hi,x⟩
    exact notMem_empty i (empty ▸ mem)
  omega

theorem ends (S : Finset ι) (v : ι → ℕ) :
    ∃ h, lost S v (h+1) = lost S v h := by
  refine ⟨S.sup v,?_⟩
  unfold lost
  exact sum_congr rfl fun i hi => by have := le_sup (f := v) hi; omega

theorem one_step {M V W r s : ℝ} (hM : M ≠ 0) (r0 : V = 2 - 4*r/M)
    (s0 : W = 2 - 4*s/M) : M/4 * (W-V) = r-s := by
  rw [r0,s0]
  field_simp
  ring

theorem homology {b h n m a a' d d' x x' y y' M : ℝ} (hM : M ≠ 0)
    (rational : b = n-a-d) (window : m = h*(n-a'-d'))
    (left : x = 2-4*a/M) (left' : x' = 2-4*a'/M)
    (right : y = 2-4*d/M) (right' : y' = 2-4*d'/M) :
    m-h*b = M*h/4 * ((x'-x)+(y'-y)) := by
  have l := one_step hM left left'
  have r := one_step hM right right'
  rw [window,rational]
  linear_combination -h * l - h * r

theorem previous {x y z : ℝ} (e : z = x+y) : z-x = y := by linarith

end
end FieldView
