import SplitArithmetic.Rows

/-! Adding one common word pays for every negative row. A further
common word lets each chain visit all the generator names. -/
namespace SplitArithmetic.Build
open Finset
variable {ι J : Type} [DecidableEq ι] {h : ℕ}

def Covers (w : Rows ι h) := ∀ i, ∃ s ∈ w, i ∈ s.val

omit [DecidableEq ι] in
theorem covers_nonempty [Nonempty ι] {w : Rows ι h} (v : Covers w) : w ≠ [] := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨s,e,_⟩ := v i
  rintro rfl
  simp at e

theorem common_word (s : Finset J) (V : J → Col ι)
    (g : ∀ j, V j ∈ differences ι h) :
    ∃ U : Rows ι h, ∀ j ∈ s, ∃ w : Rows ι h, pile w = pile U + V j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert j s _ ih =>
    obtain ⟨U,f⟩ := ih
    obtain ⟨x,y,e⟩ := g j
    refine ⟨U++y,fun i a => ?_⟩
    rcases mem_insert.mp a with rfl|b
    · exact ⟨U++x,by rw [pile_append,pile_append,e];abel⟩
    obtain ⟨w,v⟩ := f i b
    exact ⟨w++y,by rw [pile_append,pile_append,v];abel⟩

variable [Fintype ι]

theorem covering (p : 0 < h) (g : h < Fintype.card ι) : ∃ W : Rows ι h, Covers W := by
  have e (i : ι) : ∃ x : Row ι h, i ∈ x.val := by
    obtain ⟨v,u,m,_⟩ := avoid_two p g i i
    exact ⟨⟨insert i v,by rw [card_insert_of_notMem m,u];omega⟩,mem_insert_self _ _⟩
  choose f hf using e
  exact ⟨univ.toList.map f,fun i => ⟨f i,List.mem_map.mpr ⟨i,by simp,rfl⟩,hf i⟩⟩

theorem length_block (v : Finset ι) : size (block v) = v.card := by
  unfold size block
  simp only [Finset.sum_apply]
  rw [sum_comm]
  simp [piece_at]

theorem pad [Fintype J] (p : 0 < h) (g : h < Fintype.card ι)
    (V : J → Col ι) (H : J → Finset ι) (k : ∀ j, (H j).card = h-1)
    (v : ∀ j, (h:ℤ) ∣ size (V j)) :
    ∃ U : Col ι, ∃ w : J → Rows ι h,
      (∀ j, Covers (w j)) ∧ ∀ j, block (H j)+pile (w j) = U + V j := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (p.trans g)
  obtain ⟨s,u,_⟩ := avoid_two p g a a
  let Z := fun j => V j - block (H j) + block s
  have d (j : J) : Z j ∈ differences ι h := by
    apply difference_criterion p g
    have l : size (Z j) = size (V j) - size (block (H j)) + size (block s) := by
      simp [Z,size,sum_add_distrib,sum_sub_distrib]
    rw [l,length_block,length_block,k,u,sub_add_cancel]
    exact v j
  obtain ⟨Y,f⟩ := common_word univ Z d
  obtain ⟨W,hW⟩ := covering p g
  choose y hy using (fun j => f j (mem_univ _))
  refine ⟨pile W + pile Y + block s,fun j => W ++ y j,?_,?_⟩
  · intro j i
    obtain ⟨r,t,b⟩ := hW i
    exact ⟨r,List.mem_append_left _ t,b⟩
  intro j
  rw [pile_append,hy]
  unfold Z
  abel

end SplitArithmetic.Build
