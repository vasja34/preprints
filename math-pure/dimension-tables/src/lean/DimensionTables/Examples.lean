module

public import DimensionTables.Channel
public import DimensionTables.Profile

@[expose] public section
noncomputable section
namespace DimensionTables

namespace Reader

/-- Subset size in the six-edge source, applied to bit masks. -/
def vertex (i : Fin 4) : Finset (Fin 6) :=
  match i with
  | 0 => {0,1,2}
  | 1 => {0,3,4}
  | 2 => {1,3,5}
  | 3 => {2,4,5}

def edges (S : Finset (Fin 4)) : ℝ := (S.biUnion vertex).card

def mixture : Plan (Fin 4) := [(∅,1/3),({0},1/6),({0,1},1/2)]

theorem mixture_mass : pay mixture (fun _ => 1) = 1 := by
  norm_num [pay,mixture]

def cost := pay mixture edges

theorem cost_value : cost = 3 := by
  norm_num [cost,pay,mixture,edges,vertex,Finset.biUnion_insert,Finset.card_insert_of_notMem]

def first := fraction edges mixture 0
def second := fraction edges mixture 1
def last := fraction edges mixture 3

theorem first_value : first = 2 / 3 := by
  norm_num [first,fraction,pay,mixture,gain,edges,vertex,Finset.biUnion_insert,
    Finset.card_insert_of_notMem]

theorem second_value : second = 5 / 9 := by
  norm_num [second,fraction,pay,mixture,gain,edges,vertex,Finset.biUnion_insert,
    Finset.card_insert_of_notMem]

theorem last_value : last = 7 / 18 := by
  norm_num [last,fraction,pay,mixture,gain,edges,vertex,Finset.biUnion_insert,
    Finset.card_insert_of_notMem]

theorem third_value : fraction edges mixture 2 = last := by
  rw [last_value]
  norm_num [fraction,pay,mixture,gain,edges,vertex,Finset.biUnion_insert,
    Finset.card_insert_of_notMem]

def loss : ℝ := 1 - (first + second + last + last)/4

theorem loss_value : loss = 1 / 2 := by
  rw [loss,first_value,second_value,last_value]; norm_num

def plane : ℝ := (1^2/3+2^2/3)/3

theorem plane_value : plane = 5 / 9 := by norm_num [plane]

def ratio := plane / ((2:ℝ)/4)

theorem ratio_value : ratio = 10 / 9 := by norm_num [ratio,plane]

theorem pair_reject : 3 < edges {0,1} := by
  norm_num [edges,vertex,Finset.biUnion_insert,Finset.card_insert_of_notMem]

theorem equalized : (first+second+last+last)/4 = 1/2 := by
  rw [first_value,second_value,last_value]; norm_num

theorem changed_budget : pay [(({0} : Finset (Fin 4)),1/2),({0,1},1/2)] edges = 4 := by
  norm_num [pay,edges,vertex,Finset.biUnion_insert,Finset.card_insert_of_notMem]

theorem only_first : pay [(({0} : Finset (Fin 4)),1)] edges = 3 := by
  norm_num [pay,edges,vertex]

theorem edge_cuts : ∀ S : Finset (Fin 4), (S.biUnion vertex).card ≤ 3 + S.card := by
  decide

theorem feasible : Table edges (fun _ => 1) 3 := by
  have inc : Monotone edges := by
    intro S T h
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left vertex h))
  have sm : ∀ S T, edges (S ∪ T) + edges (S ∩ T) ≤ edges S + edges T := by
    intro S T
    have u : (S ∪ T).biUnion vertex = S.biUnion vertex ∪ T.biUnion vertex := by
      ext e; simp only [Finset.mem_biUnion,Finset.mem_union]; grind
    have m : (S ∩ T).biUnion vertex ⊆ S.biUnion vertex ∩ T.biUnion vertex := by
      intro e he
      simp only [Finset.mem_biUnion,Finset.mem_inter] at he ⊢
      obtain ⟨j,⟨hj1,hj2⟩,he⟩ := he
      exact ⟨⟨j,hj1,he⟩,⟨j,hj2,he⟩⟩
    unfold edges
    rw [u,←Nat.cast_add,←Nat.cast_add, Nat.cast_le]
    exact (Nat.add_le_add_left (Finset.card_le_card m) _).trans_eq
      (Finset.card_union_add_card_inter _ _)
  have size : ∀ i, edges {i} = 3 := by
    intro i; fin_cases i <;> norm_num [edges,vertex]
  refine ⟨by simp [edges],fun i => by rw [size]; norm_num,inc,
    fun _ _ h i => diminishing inc sm h i,fun _ => zero_le_one,
    fun i => by rw [size]; norm_num,?_⟩
  intro S
  rw [edges,Finset.sum_const,nsmul_eq_mul,mul_one,sub_le_iff_le_add]
  exact_mod_cast edge_cuts S

theorem changed_block : (6*(1+4)/3+3*(1+9)/4+(1+16)/5 : ℝ)/35 = 209/350 := by
  norm_num

theorem second_block : (4*(1+4)/3 + (3+9)/4 + 2/5 + 1/6 : ℝ)/21 = 307/630 := by
  norm_num

theorem shared_three : hyperMeet 8 3 3 = 1 := by decide

end Reader

end DimensionTables
