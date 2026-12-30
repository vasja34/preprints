import Observations.Dot

/-! A square integer matrix whose columns span one fixed nonzero multiple
of each basis vector has trivial kernel. Fraction-free elimination. -/
namespace Observations.Tables
variable {α : Type} [DecidableEq α] {r c : List α} {k : α} {n : Int}

def project (k : α) (w t : α → Int) := fun i => w k * t i - t k * w i

omit [DecidableEq α] in
theorem project_at (k : α) (w t : α → Int) : project k w t k = 0 := by
  unfold project; rw [Int.mul_comm,Int.sub_self]

theorem eliminate (h : k ∈ c) (f w t : α → Int) :
    dot (c.erase k) f (project k w t) =
      w k * dot c f t - t k * dot c f w := by
  rw [dot_erase h f (project_at _ _ _)]
  unfold project
  rw [dot_sub,dot_scale,dot_scale]

def ScaledInverse (r c : List α) (L : α → α → Int) (n : Int) :=
  ∀ a ∈ r, ∃ v, ∀ i ∈ r, dot c (L i) v = n * unitAt a i

theorem eliminate_square {L : α → α → Int} (d : r.Nodup) (len : c.length = r.length)
    (p : n ≠ 0) (s : ScaledInverse r c L n) (t : α → Int)
    (h : ∀ i ∈ r, dot c (L i) t = 0) : ∀ j ∈ c, t j = 0 := by
  induction r generalizing c n t with
  | nil =>
    rw [List.length_nil,List.length_eq_zero_iff] at len
    simp [len]
  | cons a r ih =>
    obtain ⟨na,dr⟩ := List.nodup_cons.mp d
    obtain ⟨w,b⟩ := s a (by simp)
    have a1 : dot c (L a) w = n := by simpa [unitAt] using b a (by simp)
    have pivot : ∃ k ∈ c, w k ≠ 0 := by
      apply Classical.byContradiction
      intro no
      exact p (a1.symm.trans (dot_null _ (fun k hk =>
        Classical.byContradiction (fun u => no ⟨k,hk,u⟩))))
    obtain ⟨k,e,z⟩ := pivot
    have rest (i) (g : i ∈ r) : dot c (L i) w = 0 := by
      have ne : i ≠ a := by rintro rfl; exact na g
      simpa [unitAt,ne] using b i (by simp [g])
    have sub : ScaledInverse r (c.erase k) L (w k*n) := by
      intro j q
      obtain ⟨v,u⟩ := s j (by simp [q])
      refine ⟨project k w v,?_⟩
      intro i g
      rw [eliminate e,u i (by simp [g]),rest i g,Int.mul_zero,Int.sub_zero,Int.mul_assoc]
    have ps : w k * n ≠ 0 := fun u => (Int.mul_eq_zero.mp u).elim z p
    have l : (c.erase k).length = r.length := by
      rw [List.length_erase_of_mem e,len,List.length_cons]; rfl
    have all : ∀ j ∈ c, project k w t j = 0 := by
      have t' := ih dr l ps sub (project k w t) (by
        intro i g
        rw [eliminate e,rest i g,h i (by simp [g]),Int.mul_zero,Int.mul_zero,Int.sub_zero])
      intro j g
      by_cases eq : j=k
      · subst j; exact project_at _ _ _
      exact t' j ((List.mem_erase_of_ne eq).mpr g)
    have base := dot_null (L a) all
    unfold project at base
    rw [dot_sub,dot_scale,dot_scale,a1,h a (by simp),Int.mul_zero] at base
    have u := (Int.mul_eq_zero.mp (by omega : t k*n=0)).resolve_right p
    intro j g
    have l' := all j g
    rw [project,u,Int.zero_mul,Int.sub_zero] at l'
    exact (Int.mul_eq_zero.mp l').resolve_left z

end Observations.Tables
