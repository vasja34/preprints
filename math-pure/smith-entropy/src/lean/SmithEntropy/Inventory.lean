module

public import SmithEntropy.Torsion

@[expose] public section
noncomputable section

/-! A finite set of readings consumes a divisor of the group order. Reading the entire affordable grid consumes it exactly. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}

theorem value_cost (x : Profile) (s : Finset Query) (p : Prime) :
    (cost x s).factorization p.val = ∑ q ∈ s, if q.1 = p then x q else 0 := by
  rw [cost,Nat.factorization_prod (fun q _ => (charge_pos x q).ne'),_root_.sum_apply]
  apply sum_congr rfl
  intro q _
  rw [charge,q.1.property.factorization_pow,Finsupp.single_apply]
  simp only [Subtype.ext_iff,eq_comm]

theorem takes_card (p : Prime) (k : ℕ) : (takes p k).card = k := by
  rw [takes,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_range]

variable {I : Type} [Fintype I] (d : I → ℕ)

theorem value_levels (s : Finset Query) (p : Prime) :
    (cost (levels d) s).factorization p.val =
      ∑ i, (s ∩ takes p ((d i).factorization p.val)).card := by
  rw [value_cost]
  have e (q : Query) : (if q.1 = p then levels d q else 0) =
      ∑ i, if q ∈ takes p ((d i).factorization p.val) then 1 else 0 := by
    by_cases h : q.1 = p <;> simp [levels,h]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←card_filter, filter_mem_eq_inter]

theorem expense [∀ i, NeZero (d i)] (s : Finset Query) :
    cost (levels d) s ∣ ∏ i, d i := by
  have ne : ∀ i ∈ univ, d i ≠ 0 := fun i _ => NeZero.ne _
  rw [← Nat.factorization_le_iff_dvd (cost_pos _ _).ne' (prod_ne_zero_iff.mpr ne)]
  intro m
  by_cases h : Nat.Prime m
  · let p : Prime := ⟨m,h⟩
    change (cost (levels d) s).factorization p.val ≤ (∏ i, d i).factorization p.val
    rw [value_levels,Nat.factorization_prod ne,_root_.sum_apply]
    exact sum_le_sum fun i _ => (card_le_card inter_subset_right).trans_eq (takes_card _ _)
  · rw [Nat.factorization_eq_zero_of_not_prime _ h]; exact Nat.zero_le _

theorem within [∀ i, NeZero (d i)] (b : ∏ i, d i ≤ B) :
    Valid B (Fintype.card I) (levels d) := by
  refine ⟨fun q => ?_,fun p i k hik => ?_,fun s => ?_⟩
  · unfold levels
    exact (sum_le_sum (g:=fun _ => 1) (fun i _ => by split <;> simp)).trans_eq (by simp)
  · apply sum_le_sum
    intro j _
    dsimp
    split <;> split <;> omega
  · have m : 0 < ∏ i, d i := prod_pos fun _ _ => NeZero.pos _
    exact (Nat.le_of_dvd m (expense d s)).trans b

theorem attained [∀ i, NeZero (d i)] (b : ∏ i, d i ≤ B) :
    order B (levels d) = ∏ i, d i := by
  have ne : ∀ i ∈ univ, d i ≠ 0 := fun i _ => NeZero.ne _
  apply Nat.factorization_inj (cost_pos _ _).ne' (prod_ne_zero_iff.mpr ne)
  ext m
  by_cases h : Nat.Prime m
  · let p : Prime := ⟨m,h⟩
    change (cost (levels d) (grid B)).factorization p.val = (∏ i, d i).factorization p.val
    rw [value_levels,Nat.factorization_prod ne,_root_.sum_apply]
    apply sum_congr rfl
    intro i _
    have sub : takes p ((d i).factorization p.val) ⊆ grid B := by
      intro q hq
      obtain ⟨hp,hk⟩ := (mem_takes _ _ _).mp hq
      apply (within d b).visible
      have e : 1 ≤ levels d q := by
        have k := single_le_sum (f:=fun j => if q.2 < (d j).factorization q.1.val then 1 else (0:ℕ))
          (fun _ _ => Nat.zero_le _) (mem_univ i)
        simpa only [hp,hk,ite_true,levels] using k
      exact e
    rw [inter_eq_right.mpr sub,takes_card]
  · rw [Nat.factorization_eq_zero_of_not_prime _ h,Nat.factorization_eq_zero_of_not_prime _ h]

end SmithEntropy.Layers
