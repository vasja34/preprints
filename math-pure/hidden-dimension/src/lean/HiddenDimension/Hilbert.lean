module

public import HiddenDimension.Integer

@[expose] public section

namespace LastCut
open Finset
variable {n : ℕ} {x a : Grid n}

/-- An integer flow that cannot be written as two nonzero integer flows. -/
def Indecomposable (x : Grid n) : Prop :=
  Flow x ∧ Integral x ∧ x ≠ 0 ∧ ∀ y z, Flow y → Integral y → Flow z → Integral z →
    x = y + z → y = 0 ∨ z = 0

theorem subtract_tree (f : Flow x) (u : Integral x) (t : Tree a) (l : a ≤ x) :
    Flow (x-a) ∧ Integral (x-a) ∧ rootMass (x-a) = rootMass x - 1 := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_⟩
  · exact fun i j => sub_nonneg.mpr (l i j)
  · intro i j h
    simp [f.low i j h,t.low i j h]
  · intro i
    simp [f.zero,t.zero]
  · intro j nz
    simp only [Pi.sub_apply,sum_sub_distrib,f.bal j nz,t.bal j nz]
    simp only [row,Pi.sub_apply,sum_sub_distrib,mul_sub]
  · exact fun i j => Count.sub (u _ _) (t.whole _ _) (l _ _)
  · simp only [rootMass,Pi.sub_apply,sum_sub_distrib]
    rw [show ∑ i, a i i = 1 from t.trace]

theorem trace_one_le (f : Flow x) (u : Integral x) (ne : x ≠ 0) : 1 ≤ rootMass x := by
  obtain ⟨r,p⟩ := f.exists_root ne
  exact (Count.unit (u _ _) p).trans
    (single_le_sum (fun i _ => f.pos i i) (mem_univ r))

theorem hilbert_basis : Indecomposable x ↔ Tree x := by
  constructor
  · rintro ⟨f,u,ne,h⟩
    obtain ⟨a,t,l⟩ := component f u ne
    obtain ⟨g,v,_⟩ := subtract_tree f u t l
    have z := (h a (x-a) t.toFlow t.whole g v (add_sub_cancel _ _).symm).resolve_left t.nonzero
    exact (sub_eq_zero.mp z).symm ▸ t
  · intro t
    refine ⟨t.toFlow,t.whole,t.nonzero,?_⟩
    intro y z fy uy fz uz e
    by_contra! p
    have h := t.trace
    rw [e] at h
    have sum : rootMass (y+z) = rootMass y + rootMass z := by
      simp only [rootMass,Pi.add_apply,sum_add_distrib]
    linarith [trace_one_le fy uy p.1, trace_one_le fz uz p.2]

theorem integer_forest (f : Flow x) (u : Integral x) (k : ℕ) (tr : rootMass x = k) :
    ∃ a : Fin k → Grid n, (∀ s, Tree (a s)) ∧ ∀ i j, ∑ s, a s i j = x i j := by
  induction k generalizing x with
  | zero =>
    have e : x = 0 := by
      by_contra ne
      rw [Nat.cast_zero] at tr
      linarith [trace_one_le f u ne]
    exact ⟨Fin.elim0,fun i => i.elim0,by simp [e]⟩
  | succ k ih =>
    have ne : x ≠ 0 := by
      intro z
      simp [z,rootMass] at tr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨a,t,l⟩ := component f u ne
    obtain ⟨g,v,m⟩ := subtract_tree f u t l
    rw [Nat.cast_succ] at tr
    obtain ⟨b,w,h⟩ := ih g v (m.trans (by linarith))
    refine ⟨Fin.cons a b,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact t
      · rename_i i
        simpa using w i
    · intro i j
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,h,Pi.sub_apply]
      ring

theorem generating (f : Flow x) (u : Integral x) :
    ∃ (k : ℕ) (a : Fin k → Grid n), (∀ s, Indecomposable (a s)) ∧
    (∀ i j, ∑ s, a s i j = x i j) ∧ rootMass x = k := by
  obtain ⟨k,v⟩ := count_sum (fun i => show Count (x i i) from u i i)
  obtain ⟨a,t,h⟩ := integer_forest f u k v
  exact ⟨k,a,fun i => hilbert_basis.mpr (t i),h,v⟩

end LastCut
