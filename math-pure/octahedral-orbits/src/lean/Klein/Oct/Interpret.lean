import Klein.Oct.Check
import Klein.Oct.Faces
namespace Klein.Oct
open V
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem value_list (m n d : F) (hm : standard m) (hn : standard n)
    (h : 4*d^2/(m*n) = 0 ∨ 4*d^2/(m*n) = 1 ∨ 4*d^2/(m*n) = 2) :
    ∃ i, d = values m n i := by
  have t (x y : F) (hx : standard x) (hy : standard y) :
      allI (n:=173) (fun z =>
        let v : F := z
        decide ((4*v^2/(x*y) = 0 ∨ 4*v^2/(x*y) = 1 ∨ 4*v^2/(x*y) = 2) →
          ∃ i, v = values x y i)) = true := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (all_iff.mp (t m n hm hn) d) h

theorem shortEdge.values_exist {a b : V} (h : shortEdge a b) (ha : standard a.N)
    (hb : standard b.N) : ∃ i, a.dot b = values a.N b.N i :=
  value_list _ _ _ ha hb h

variable {a b c : V}

theorem admissible_of_face (ha : a.N ≠ 0) (hb : b.N ≠ 0) (hc : c.N ≠ 0)
    (h : FaceOK a b c) :
    admissible a.N b.N c.N (a.dot b) (a.dot c) (b.dot c) = true := by
  have hn := mul_ne_zero (mul_ne_zero ha hb) hc
  simp only [admissible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.and_eq_false_iff,beq_eq_false_iff_ne]
  have t := h.2.2.2.1
  rcases t with e|e|e|e
  · exact .inl (.inl (.inl ((div_eq_iff hn).mp e)))
  · exact .inl (.inl (.inr ((div_eq_iff hn).mp e)))
  · exact .inr ⟨(div_eq_iff hn).mp e,or_iff_not_imp_left.mpr (fun ee => h.2.2.2.2 e (not_not.mp ee))⟩
  · exact .inl (.inr ((div_eq_iff hn).mp e))

theorem six_iff (ha : a.N ≠ 0) (hb : b.N ≠ 0) (hc : c.N ≠ 0) :
    special a.N b.N c.N (a.dot b) (a.dot c) (b.dot c) = true ↔ minor a b c = 6 := by
  rw [special,beq_iff_eq,minor,div_eq_iff (mul_ne_zero (mul_ne_zero ha hb) hc)]

theorem no_excluded (s : F) : excluded (s^2) = false := by
  have ht : allI (n:=173) (fun x => !(excluded ((x : F)^2))) = true := by decide +kernel
  have t : (!excluded (s^2)) = true := all_iff.mp ht s
  simpa using t

theorem sound {g : G} (r : Rep g c) (hc : standard c.N)
    (h : cert a b c.N (E.dot c) (a.dot c) (b.dot c) = true) : g ∈ H := by
  simp only [cert,discriminant,no_excluded,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨eq,nz⟩,pos⟩,neg⟩ := h
  rw [←sq] at eq
  apply small_mem nz r hc
  rw [← recovers]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq.symm with e|e
  · rw [e]
    exact pos
  · rw [e]
    exact neg

theorem checked {i j : I} {g : G} (q : Quad 1 (el i) (el j) g)
    (r : Rep g c) (hc : standard c.N)
    (guard : minor E (root i) (root j) = 6 →
      minor E (root i) c = 6 ∧ minor E (root j) c = 6 ∧ minor (root i) (root j) c = 6) :
    g ∈ H := by
  have a := q.swap_last.geometry rep_E (rep_el i) r
  have b := q.move_b.geometry rep_E (rep_el j) r
  have d := q.move_a.geometry (rep_el i) (rep_el j) r
  have ne := rep_E.ne
  have ni := root_ne i
  have nj := root_ne j
  have en : E.N = 4 := by decide
  have v : eligible (root i) (root j) c.N (E.dot c) ((root i).dot c) ((root j).dot c) = true := by
    unfold eligible
    dsimp only
    rw [← en]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨admissible_of_face ne ni r.ne a,admissible_of_face ne nj r.ne b⟩,
      admissible_of_face ni nj r.ne d⟩,?_⟩
    by_cases h : minor E (root i) (root j) = 6
    · exact .inr ⟨⟨(six_iff ne ni r.ne).mpr (guard h).1,(six_iff ne nj r.ne).mpr (guard h).2.1⟩,
        (six_iff ni nj r.ne).mpr (guard h).2.2⟩
    · exact .inl (Bool.eq_false_iff.mpr (fun w => h ((six_iff ne ni nj).mp w)))
  obtain ⟨l,hl⟩ := a.2.1.values_exist (Or.inl en) hc
  obtain ⟨m,hm⟩ := a.2.2.1.values_exist (root_norm i) hc
  obtain ⟨n,hn⟩ := b.2.2.1.values_exist (root_norm j) hc
  rw [en] at hl
  have hv := all_iff.mp (all_iff.mp table i) j
  simp only [q.pair,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hv
  have e : verify (root i) (root j) c.N = true := by
    rcases hc with h|h
    · rw [h]
      exact hv.1
    · rw [h]
      exact hv.2
  have t := all_iff.mp (all_iff.mp (all_iff.mp e l) m) n
  dsimp only at t
  rw [←hl,←hm,←hn,v] at t
  exact sound r hc (by simpa using t)

end Klein.Oct
