import SplitArithmetic.Arity

/-! Check the passage from formal cokernels to nonempty assemblies
also for the realizations of arity greater than two. -/
namespace SplitArithmetic.Build
open Matrix
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
  {P : ArrayZ ι} {h : ℕ} {q : Col ι →ₗ[ℤ] G} {L : Submodule ℤ G}

theorem two_spares (p : 0 < h) (a : Arity h P) : Growing P := by
  have n (i) : 0 ≤ P.col i := fun j => a.natural j i
  refine ⟨n,a.reaches,fun i => ?_⟩
  have l : size (P.col i) = h+1 := a.length i
  have v : P.col i ≠ 0 := by
    rintro u
    rw [u] at l
    simp [size] at l
    omega
  obtain ⟨j,e⟩ := locate (show Bag (P.col i) from ⟨n _,v⟩)
  obtain ⟨r,b,g⟩ := peel (n i) e
  have d : r ≠ 0 := by
    rintro u
    rw [g,u,add_zero] at l
    simp [size,piece_at] at l
    omega
  obtain ⟨k,t⟩ := locate (show Bag r from ⟨b,d⟩)
  obtain ⟨z,u,w⟩ := peel b t
  exact ⟨j,k,z,u,by rw [g,w,add_assoc]⟩

theorem reversible (p : 0 < h) (a : Arity h P) (e : Presents P q)
    {x y : Col ι} (u : Bag x) (v : Bag y) :
    Trade P x y ↔ q x = q y := by
  rw [compare_growing (two_spares p a) u v,← sub_eq_zero,← map_sub,
    ← LinearMap.mem_ker,e.2,LinearMap.mem_range]
  exact exists_congr fun z => eq_comm

theorem all_bags [Nonempty ι] (p : 0 < h) (a : Arity h P) (e : Presents P q)
    (v : G) : ∃ x, Bag x ∧ q x = v := by
  obtain ⟨z,rfl⟩ := e.1 v
  obtain ⟨x,y,u,t,rfl⟩ := parts z
  obtain ⟨i,_⟩ := locate t
  obtain ⟨w,b,k⟩ := absorb (two_spares p a) t.1 i
  have r := (reversible p a e u (bag_more u (add_nonneg (show 0 ≤ y from t.1) b))).mp (k x u)
  rw [map_add,map_add] at r
  have k₀ : q y + q w = 0 := add_left_cancel (r.symm.trans (add_zero _).symm)
  exact ⟨x+w,bag_more u b,by rw [map_add,map_sub,eq_neg_of_add_eq_zero_right k₀,sub_eq_add_neg]⟩

theorem stationary_bags (p : 0 < h) (a : Arity h P) (e : Realizes P q L)
    {z : Col ι} (b : Bag z) : trays P z ↔ q z ∈ L := by
  rw [← e.2,Submodule.mem_map]
  constructor
  · rintro ⟨x,y,u,v,t,r⟩
    rw [reversible p a e.1 (bag_more b v.1) u,map_add] at t
    refine ⟨x-y,?_,by rw [map_sub,← t,add_sub_cancel_right]⟩
    rw [LinearMap.mem_ker,relations_at,boundary,sub_eq_zero,eq_comm,mulVec_sub,
      sub_eq_sub_iff_add_eq_add]
    exact r
  rintro ⟨d,f,g⟩
  obtain ⟨i,_⟩ := locate b
  let : Nonempty ι := ⟨i⟩
  obtain ⟨x,y,u,v,rfl⟩ := parts d
  rw [LinearMap.mem_ker,relations_at,boundary,sub_eq_zero,eq_comm,mulVec_sub,
      sub_eq_sub_iff_add_eq_add] at f
  rw [map_sub,sub_eq_iff_eq_add] at g
  exact ⟨x,y,u,v,(reversible p a e.1 (bag_more b v.1) u).mpr (by rw [map_add,← g]),f⟩

end SplitArithmetic.Build
