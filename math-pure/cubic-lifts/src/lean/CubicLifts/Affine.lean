module

public import CubicLifts.Rank

/-! The polynomial-family observable can equally be acquired by summing
the labelled character over all affine points. -/
@[expose] public section
namespace CubicLifts.Family
open Finset Polynomial
variable {p k : ℕ} [Fact p.Prime] {ι J : Type} [Fintype ι]

noncomputable def affine (f : (Level p k)[X]) (m : Level p k) : ℂ :=
  ∑ P : Level p k × Level p k with f.eval P.1 = P.2^2, ZMod.stdAddChar (P.2-m*P.1)

theorem by_lines (f : (Level p k)[X]) (m : Level p k) : affine f m = response f m := by
  unfold affine response amplitude
  rw [← sum_fiberwise (univ.filter fun P : Level p k × Level p k => f.eval P.1 = P.2^2)
    (fun P => P.2-m*P.1)]
  apply sum_congr rfl
  intro t _
  rw [filter_filter]
  let s := univ.filter (fun P : Level p k × Level p k => f.eval P.1 = P.2^2 ∧ P.2-m*P.1=t)
  have eq (P) (h : P ∈ s) : P.2 = m*P.1+t := by
    linear_combination (mem_filter.mp h).2.2
  have num : s.card = counts f m t := by
    refine card_bij' (fun P _ => P.1) (fun x _ => (x,m*x+t)) ?_ ?_ ?_ (by intros;rfl)
    · intro P hp
      exact mem_filter.mpr ⟨mem_univ _,by
        rw [line_eval,← eq P hp,(mem_filter.mp hp).2.1,sub_self]⟩
    · intro x hx
      have h := (mem_filter.mp hx).2
      rw [line_eval] at h
      exact mem_filter.mpr ⟨mem_univ _,sub_eq_zero.mp h,add_sub_cancel_left _ _⟩
    · intro P hp;exact Prod.ext rfl (eq P hp).symm
  change ∑ P ∈ s, ZMod.stdAddChar (P.2-m*P.1) = _
  calc
    _ = ∑ _P ∈ s, ZMod.stdAddChar t := sum_congr rfl (by
      intro P hp;rw [(mem_filter.mp hp).2.2])
    _ = _ := by simp [num,nsmul_eq_mul]

theorem affine_rank (f : (Level p k)[X]) (h : ι → (Level p k)[X]) (m : J → Level p k)
    (α : ι → ZMod p) (hp : (2:ZMod p) ≠ 0) (hg : Regular f h m α) :
    Function.Injective (fun (u : Fibre k α) j => affine (model f h u.val) (m j)) ↔
      Full f h m α := by
  simp only [by_lines]
  exact rank_iff f h m α hp hg

end CubicLifts.Family
