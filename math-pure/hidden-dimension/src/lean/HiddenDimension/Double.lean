module

public import HiddenDimension.Atoms
public import HiddenDimension.Chart

@[expose] public section

namespace DoubleSpace
open Submodule Opposite FlagRanks
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
   {n : ℕ} {X D : ℕ → Submodule K W}

def dup : W →ₗ[K] W × W := LinearMap.id.prod LinearMap.id
def left (Y : Submodule K W) := (⊤ : Submodule K W).prod Y
def right (Y : Submodule K W) := Y.prod (⊤ : Submodule K W)
def diagonal (Y : Submodule K W) := Y.map dup

theorem opposite_left {U Y : Submodule K W} (h : IsCompl U Y) :
    IsCompl (diagonal U) (left Y) := by
  refine isCompl_iff.mpr ⟨disjoint_def.mpr ?_,codisjoint_iff.mpr (top_unique ?_)⟩
  · intro z u b
    obtain ⟨x,hx,rfl⟩ := mem_map.mp u
    have q := disjoint_def.mp h.disjoint x hx (mem_prod.mp b).2
    rw [q,map_zero]
  · rintro ⟨a,b⟩ _
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp (show b ∈ U ⊔ Y by simp [h.sup_eq_top])
    refine mem_sup.mpr ⟨dup x,mem_map.mpr ⟨x,hx,rfl⟩,(a-x,y),⟨mem_top,hy⟩,?_⟩
    exact Prod.ext (add_sub_cancel _ _) rfl

theorem opposite_right {U Y : Submodule K W} (h : IsCompl U Y) :
    IsCompl (diagonal U) (right Y) := by
  refine isCompl_iff.mpr ⟨disjoint_def.mpr ?_,codisjoint_iff.mpr (top_unique ?_)⟩
  · intro z u b
    obtain ⟨x,hx,rfl⟩ := mem_map.mp u
    have q := disjoint_def.mp h.disjoint x hx (mem_prod.mp b).1
    rw [q,map_zero]
  · rintro ⟨a,b⟩ _
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp (show a ∈ U ⊔ Y by simp [h.sup_eq_top])
    refine mem_sup.mpr ⟨dup x,mem_map.mpr ⟨x,hx,rfl⟩,(y,b-x),⟨hy,mem_top⟩,?_⟩
    exact Prod.ext rfl (add_sub_cancel _ _)

theorem axes : IsCompl (left (⊥ : Submodule K W)) (right (⊥ : Submodule K W)) := by
  refine isCompl_iff.mpr ⟨disjoint_def.mpr ?_,codisjoint_iff.mpr (top_unique ?_)⟩
  · intro z a b
    exact Prod.ext (mem_prod.mp b).1 (mem_prod.mp a).2
  · rintro ⟨x,y⟩ _
    exact mem_sup.mpr ⟨(x,0),⟨mem_top,zero_mem _⟩,(0,y),⟨zero_mem _,mem_top⟩,by simp⟩

theorem recorded (U Y Z : Submodule K W) :
    FlagRanks.rank (diagonal U ⊓ (left Y ⊓ right Z)) =
       FlagRanks.rank (U ⊓ (Y ⊓ Z)) := by
  have e : diagonal U ⊓ (left Y ⊓ right Z) = diagonal (U ⊓ (Y ⊓ Z)) := by
    ext x
    constructor
    · rintro ⟨u,y,z⟩
      obtain ⟨w,hw,rfl⟩ := mem_map.mp u
      exact mem_map.mpr ⟨w,⟨hw,(mem_prod.mp y).2,(mem_prod.mp z).1⟩,rfl⟩
    · intro u
      obtain ⟨w,⟨hw,h₁,h₂⟩,rfl⟩ := mem_map.mp u
      exact ⟨mem_map.mpr ⟨w,hw,rfl⟩,⟨mem_top,h₁⟩,⟨h₂,mem_top⟩⟩
  have inj : Function.Injective (dup : W →ₗ[K] W × W) :=
    fun _ _ h => congrArg Prod.fst h
  unfold FlagRanks.rank
  rw [e,diagonal,← (Submodule.equivMapOfInjective dup inj (U ⊓ (Y ⊓ Z))).finrank_eq]

theorem chart (p : Prescribed n X D) {Y : ℕ → Fin 2 → Submodule K W}
    (a : Realizes n X D Y) :
    ∃ A B C : ℕ → Submodule K (W × W), Exact n A B C ∧
      ∀ i j, i ≤ n → j ≤ n → table A B C i j = FlagRanks.rank (X i ⊓ D j) := by
  let y := fun (k : Fin 2) (i : ℕ) => Y (min i n) k
  have mono (k : Fin 2) : Monotone (y k) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < n
    · simpa [y,min_eq_left (show i ≤ n by omega), min_eq_left (show i+1 ≤ n from hi)]
        using a.1 i hi k
    · simp [y,min_eq_right (show n ≤ i by omega),min_eq_right (show n ≤ i+1 by omega)]
  have down : Antitone (fun i => X (min i n)) := by
    apply antitone_nat_of_succ_le
    intro i
    by_cases hi : i < n
    · simpa [min_eq_left (show i ≤ n by omega),min_eq_left (show i+1 ≤ n from hi)]
        using (p.2.2.2.2.1 i hi).1
    · simp [min_eq_right (show n ≤ i by omega),min_eq_right (show n ≤ i+1 by omega)]
  have z (k : Fin 2) : y k 0 = ⊥ := by
    have h := (a.2 0 (by omega)).1 k
    rw [p.1] at h
    simpa [y] using h.inf_eq_bot
  have u (k : Fin 2) : y k n = ⊤ := by
    have h := (a.2 n le_rfl).1 k
    rw [p.2.1] at h
    simpa [y] using h.sup_eq_top
  refine ⟨fun i => left (y 0 i),fun i => right (y 1 i),fun i => diagonal (X (min i n)),
    ⟨fun _ _ h => prod_mono le_rfl (mono 0 h),fun _ _ h => prod_mono (mono 1 h) le_rfl,
     fun _ _ h => map_mono (down h),?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    exact ⟨opposite_left ((a.2 _ (min_le_right i n)).1 0),
       opposite_right ((a.2 _ (min_le_right i n)).1 1)⟩
  · simp only [z]
    exact axes
  · simp [u,left]
  · simp [u,right]
  · simp [p.2.1,diagonal]
  · intro i j hi hj
    have d : Y j 0 ⊓ Y j 1 = D j := by
      rw [← (a.2 j hj).2]
      ext x
      rw [mem_inf,mem_iInf,Fin.forall_fin_two]
    unfold table y
    rw [recorded, min_eq_left hi,min_eq_left hj,d]

end DoubleSpace
