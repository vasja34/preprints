module

public import HiddenDimension.Views

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ} {x a : Grid n} {r : Level n}

theorem view_mix (full : Bool) (y z : Grid n) (u w : ℝ) :
    view full (u • y + w • z) = u • view full y + w • view full z := by
  cases full <;> ext <;> simp [view,row,sum_add_distrib,← mul_sum]

theorem Path.extreme (p : Path a r) (full : Bool) :
    view full (normed a) ∈ Set.extremePoints ℝ (polytope n full) := by
  rw [mem_extremePoints_iff_left]
  refine ⟨p.normal_data full,?_⟩
  rintro _ ⟨y,fy,vy,rfl⟩ _ ⟨z,fz,_,rfl⟩ ⟨u,w,up,wp,_,h⟩
  have rows (i : Level n) :
      u * row y i + w * row z i = (volume a)⁻¹ * row a i := by
    rw [← row_scale _ a]
    exact congrArg (fun b : Record n => b.1 i) h
  have diag (i : Level n) :
      u * y i i + w * z i i = (volume a)⁻¹ * a i i :=
    congrArg (fun b : Record n => b.2.1 i) h
  have across (i : Level n) :
      u * missed y i + w * missed z i = (volume a)⁻¹ * missed a i := by
    have top : u * above y i + w * above z i = (volume a)⁻¹ * above a i := by
      simp only [above,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases l : i < j
      · simpa only [ite_eq_left l] using rows j
      · simp [l]
    rw [fy.resource,fz.resource,p.resource]
    simp only [mul_add,mul_sub]
    linarith only [top,diag i,rows i]
  apply congrArg (view full)
  refine p.rigid fy vy ?_ ?_ ?_
  · intro i pos
    by_contra ne
    have e := diag i
    rw [p.root,ite_eq_right ne,mul_zero] at e
    exact (add_pos_of_pos_of_nonneg (mul_pos up pos)
      (mul_nonneg wp.le (fz.pos i i))).ne' e
  · intro i pos
    by_contra! neg
    exact (add_pos_of_pos_of_nonneg (mul_pos up pos) (mul_nonneg wp.le (fz.row_pos i))).not_ge
      ((rows i).le.trans (mul_nonpos_of_nonneg_of_nonpos
        (inv_pos.mpr (p.size_pos p.nonzero)).le neg))
  · intro i nz pos
    have e := across i
    rw [(p.tight i).mpr (p.order i nz pos).2,mul_zero] at e
    apply (fy.tight i).mp
    by_contra ne
    exact (add_pos_of_pos_of_nonneg (mul_pos up (lt_of_le_of_ne (fy.missed_pos i) (Ne.symm ne)))
      (mul_nonneg wp.le (fz.missed_pos i))).ne' e

theorem vertices (full : Bool) (v : Record n) :
    v ∈ Set.extremePoints ℝ (polytope n full) ↔
      ∃ a r, Path a r ∧ view full (normed a) = v := by
  constructor
  · rw [mem_extremePoints_iff_left]
    rintro ⟨⟨x,f,b,rfl⟩,e⟩
    have ne : x ≠ 0 := by intro z; simp [volume,row,z] at b
    obtain ⟨a,r,p,s⟩ := f.path ne
    obtain ⟨y,g,d,u,w,up,wp,sum,h⟩ := f.cut_path b p s
    refine ⟨a,r,p,e _ (p.normal_data full) _ ⟨y,g,d,rfl⟩ ⟨u,w,up,wp,sum,?_⟩⟩
    rw [← view_mix,h]
  · rintro ⟨a,r,p,rfl⟩
    exact p.extreme full

noncomputable def seen (v : Record n) : Finset (Fin n) :=
  univ.filter fun i => 0 < v.1 i.succ

theorem Path.seen_mask (p : Path a r) (full : Bool) :
    seen (view full (normed a)) = mask a := normed_mask a (p.size_pos p.nonzero)

theorem vertex_bijection (n : ℕ) (full : Bool) :
    Set.BijOn seen (Set.extremePoints ℝ (polytope n full))
      (Set.univ \ {∅} : Set (Finset (Fin n))) := by
  constructor
  · intro v hv
    obtain ⟨a,r,p,rfl⟩ := (vertices _ _).mp hv
    rw [p.seen_mask]
    exact ⟨Set.mem_univ _,p.mask_pos.ne_empty⟩
  constructor
  · intro v hv b hb e
    obtain ⟨a,r,p,rfl⟩ := (vertices _ _).mp hv
    obtain ⟨y,s,q,rfl⟩ := (vertices _ _).mp hb
    rw [p.seen_mask,q.seen_mask] at e
    rw [p.same_mask q e]
  · intro s h
    obtain ⟨a,r,p,e⟩ := realizable_mask s (ne_empty_iff_nonempty.mp h.2)
    exact ⟨_,p.extreme full,(p.seen_mask full).trans e⟩

theorem vertex_count (n : ℕ) (full : Bool) :
    (Set.extremePoints ℝ (polytope n full)).ncard = 2^n - 1 := by
  rw [(vertex_bijection n full).ncard_eq,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_finset,Fintype.card_fin]

end LastCut
