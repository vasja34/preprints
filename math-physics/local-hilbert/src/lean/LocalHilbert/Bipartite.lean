module

public import LocalHilbert.Fields

/-! Bipartite sign states, their exact overlap, and a three-edge obstruction. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset
open scoped Classical
variable {k : ℕ}

def graph (B : Mat k) : Screen k :=
  WithLp.toLp 2 (fun p => sign (p.2 (B p.1)) / size k)

theorem overlap (A B : Mat k) :
    inner ℝ (graph A) (graph B) = 1 / size (rank (A-B)) := by
  have hs (u : Vec k) (v : Form k) :
      sign (v (A u))/size k * (sign (v (B u))/size k) =
        sign (v ((A-B) u)) / (size k*size k) := by
    rw [div_mul_div_comm,←sign_add,LinearMap.sub_apply,map_sub,sub_eq_add_neg,neg_vec]
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [graph,Real.inner_apply,hs,←Finset.sum_div,sum_sign,sum_to_zero]
  have h : size (rank (A-B)) * nullSize (A-B) = size k := rank_null _
  have hr := size_pos (rank (A-B))
  have hk := size_pos k
  field_simp
  linarith only [h]

theorem unit_graph (A : Mat k) : ‖graph A‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,overlap,sub_self,(rank_zero _).mpr rfl]
  norm_num [size]

theorem graph_distance (A B : Mat k) :
    dist (graph A) (graph B)^2 = 2*(1-1/size (rank (A-B))) := by
  rw [dist_eq_norm,norm_sub_sq_real,unit_graph,unit_graph,overlap]
  ring

theorem logarithm (A B : Mat k) :
    -2 * Real.log |inner ℝ (graph A) (graph B)| = 2 * rank (A-B) * Real.log 2 := by
  rw [overlap,size,abs_of_pos (by positivity),one_div,Real.log_inv,Real.log_pow]
  ring

def lamp (i : Fin 2) : Bit := i.val

theorem triangle :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
      sign (lamp i * lamp j + lamp i * lamp l + lamp j * lamp l)) = 0 := by
  have h₀ : lamp 0 = 0 := rfl
  have h₁ : lamp 1 = 1 := rfl
  simp [Fin.sum_univ_two,h₀,h₁,char_two (1:Bit)]

end LocalHilbert
