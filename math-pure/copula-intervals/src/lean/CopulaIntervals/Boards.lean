module

public import CopulaIntervals.Extrema

@[expose] public section
namespace OrderFiftyFour
open Prefix

/-- Each member of the list represents two permutations. -/
noncomputable def board (p : Pair) (i j : ℕ) : ℝ := (mass p i j:ℝ) / 2

theorem one_word {p : List ℕ} (hp : p.Perm labels) : RealCopula 54 (OrderSeven.counts p) := by
  have len : p.length = 54 := hp.length_eq
  have xmem (i x : ℕ) (hx : x ∈ p.take i) : 0 < x ∧ x ≤ 54 := by
    have h := hp.mem_iff.mp (List.mem_of_mem_take hx)
    have r : labels = List.range' 1 54 := by decide
    rw [r,List.mem_range'] at h
    obtain ⟨v,hv,rfl⟩ := h
    omega
  constructor
  · intro i hi
    have z : (p.take i).countP (fun c => decide (c ≤ 0)) = 0 := by
      refine List.countP_eq_zero.mpr fun x hx => ?_
      simpa using (ne_of_gt (xmem i x hx).1)
    have t : (p.take i).countP (fun c => decide (c ≤ 54)) = i := by
      rw [List.countP_eq_length.mpr (fun x hx => decide_eq_true (xmem i x hx).2)]
      simp [len, min_eq_left hi]
    have b : (p.take 54).countP (fun c => decide (c ≤ i)) = i := by
      rw [List.take_of_length_le len.le, hp.countP_eq]
      interval_cases i <;> decide +kernel
    unfold OrderSeven.counts OrderSeven.count
    rw [z,t,b]
    simp
  · intro i j k l u _ v _
    have cut : p.take j = p.take i ++ (p.drop i).take (j-i) := by
      rw [← List.take_add, Nat.add_sub_of_le u]
    let c := (p.drop i).take (j-i)
    have inc : c.countP (fun a => decide (a ≤ k)) ≤ c.countP (fun a => decide (a ≤ l)) :=
      List.countP_mono_left (fun _ _ h => decide_eq_true ((of_decide_eq_true h).trans v))
    unfold OrderSeven.counts OrderSeven.count
    simp only [cut, List.countP_append]
    dsimp [c] at inc
    push_cast
    norm_cast
    omega

theorem each_board {p : Pair} (hp : p ∈ plans) : RealCopula 54 (board p) := by
  obtain ⟨x,y⟩ := both_perms p hp
  have hx := one_word x
  have hy := one_word y
  have eq (i j : ℕ) : board p i j =
       (OrderSeven.counts p.1 i j + OrderSeven.counts p.2 i j) / 2 := by
    simp [board,mass,OrderSeven.counts,OrderSeven.count]
  constructor
  · intro i hi
    obtain ⟨a,b,c,d⟩ := hx.1 i hi
    obtain ⟨e,f,g,h⟩ := hy.1 i hi
    rw [eq,eq,eq,eq,a,b,c,d,e,f,g,h]
    exact ⟨by ring,by ring,by ring,by ring⟩
  · intro i j k l u v w z
    simp only [eq]
    linarith [hx.2 i j k l u v w z,hy.2 i j k l u v w z]

theorem board_within {p : Pair} (hp : p ∈ plans) : Within 54 low high (board p) := by
  intro i j hi hj
  have eq := (integer_limits hi hj).1 p hp
  have l : (2:ℝ)*low i j ≤ mass p i j := by exact_mod_cast eq.1
  have r : (mass p i j:ℝ) ≤ 2*high i j := by exact_mod_cast eq.2
  unfold board
  constructor <;> linarith

theorem all_attained : Coherent 54 low high := by
  intro i j hi hj
  obtain ⟨_,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := integer_limits hi hj
  refine ⟨⟨board p,each_board hp,board_within hp,?_⟩,⟨board q,each_board hq,board_within hq,?_⟩⟩
  · have a : (mass p i j:ℝ) = 2*low i j := by exact_mod_cast ep
    unfold board
    linarith
  · have a : (mass q i j:ℝ) = 2*high i j := by exact_mod_cast eq
    unfold board
    linarith

theorem width_one : Endpoints 54 low high :=
  coherent_endpoints all_attained (fun _ _ hi hj => (endpoints_exact hi hj).2.2)

end OrderFiftyFour
