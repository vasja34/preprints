module

public import LocalHilbert.FourControl
public import LocalHilbert.Subspace

/-! Comparing two planes of shifts at identical dimension and cardinality. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Four

def plane (D : Mat 4) : Bit × Bit →+ Mat 4 where
  toFun x := x.1 • (1 : Mat 4) + x.2 • D
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel

theorem three_values (D : Mat 4) (x : Bit × Bit) (hx : x ≠ 0) :
    plane D x = 1 ∨ plane D x = D ∨ plane D x = 1+D := by
  rcases x with ⟨a,b⟩
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [plane] at hx ⊢

theorem free_plane (D : Mat 4) (hd : rank D = 4) (he : rank (1+D) = 4) :
    Free (plane D) := by
  intro x hx
  have h : rank (plane D x) = 4 := by
    rcases three_values D x hx with e|e|e <;> rw [e]
    · exact rank_id 4
    · exact hd
    · exact he
  obtain ⟨unit,hu⟩ := invertible_of_full h
  exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv unit,hu.symm⟩

theorem both_planes : Free (plane X) ∧ Free (plane Y) ∧
    Function.Injective (plane X) ∧ Function.Injective (plane Y) := by
  have hx := free_plane X all_full.2.1 all_full.2.2
  have hy := free_plane Y field_ranks.1 (by rw [complement]; exact field_ranks.2)
  exact ⟨hx,hy,free_inj (by decide) hx,free_inj (by decide) hy⟩

theorem reciprocal : Reciprocal (plane Y) (plane Y) := by
  intro x hx
  rcases three_values Y x hx with e|e|e
  · exact ⟨(1,0),by decide,by rw [e]; simp [plane]⟩
  · refine ⟨(1,1),by decide,?_⟩
    rw [e,show plane Y (1,1) = 1+Y by simp [plane],complement]
    exact field_pair.2
  · refine ⟨(0,1),by decide,?_⟩
    rw [e,show plane Y (0,1) = Y by simp [plane],complement]
    exact field_pair.1

theorem plane_values : width (Bit × Bit) = 4 ∧ factor (Bit × Bit) 4 = 30/13 := by
  norm_num [factor,width,size,Bit,ZMod.card]

theorem comparison_plane :
    ∃ f : Mat 4 → Panel (Bit × Bit) 4, Short f 1 ∧
      ∀ a, a ≠ 0 → ∀ A, dist (f (A+plane Y a)) (f A)^2 = 30/13 := by
  rw [←plane_values.2]
  exact family_sharp (by decide) both_planes.2.1 both_planes.2.1 reciprocal

theorem attained :
    ∃ f : Mat 4 → Screen, Short f 1 ∧
      energy f 1 + energy f X + energy f (1+X) =
        3 * Fintype.card (Mat 4) * (55/24 : ℝ) := by
  obtain ⟨f,hs,hf⟩ := mean_sharp
  refine ⟨f,hs,?_⟩
  unfold energy
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  have e (A : Mat 4) :
      dist (f (A + 1)) (f A) ^ 2 + dist (f (A + X)) (f A) ^ 2 +
        dist (f (A + (1 + X))) (f A) ^ 2 = 3 * (55 / 24 : ℝ) := by
    rw [(hf A).1,(hf A).2.1,(hf A).2.2]
    norm_num
  simp_rw [e]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

/-- Successor under X, starting with the first basis vector. -/
def orbit : Fin 15 → Fin 16 := ![1,2,4,8,3,6,12,11,5,10,7,14,15,13,9]

theorem orbit_table :
    (∀ i, X (u (orbit i)) = u (orbit (i+1))) ∧
    (∀ x : Fin 16, x ≠ 0 → ∃ i, orbit i = x) ∧
    (∀ i j, recode i (X (u j)) = X (recode i (u j)) ∧ recode i (u i.succ) = u 1) := by
  decide +kernel

theorem recode_table (i : Fin 15) :
    recode i (u i.succ) = u 1 ∧ recode i * X = X * recode i := by
  refine ⟨(orbit_table.2.2 i 0).2, LinearMap.ext fun x => ?_⟩
  obtain ⟨j,rfl⟩ := vec_all x
  exact (orbit_table.2.2 i j).1

end LocalHilbert.Four
