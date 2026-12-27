module

public import SmithEntropy.Fill
public import SmithEntropy.Cap

@[expose] public section
noncomputable section

/-! Prime-weighted lengths use one common plan. Work with finite prime sums before passing to a limit. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}

def support (d : ℕ) : Finset Prime := d.primeFactors.subtype Nat.Prime

def localLog (d : ℕ) (p : Prime) := (d.factorization p.val : ℝ) * log p.val

theorem log_prime (p : Prime) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.property.one_lt)

theorem total_log (d : ℕ) : ∑ p ∈ support d, localLog d p = log d := by
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
  refine sum_bij (fun p _ => p.val) ?_ ?_ ?_ (fun p _ => rfl)
  · intro p hp;exact mem_subtype.mp hp
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro p hp
    exact ⟨⟨p,(Nat.mem_primeFactors.mp hp).1⟩,mem_subtype.mpr hp,rfl⟩

theorem partial_log (d : ℕ) (s : Finset Prime) : ∑ p ∈ s, localLog d p ≤ log d := by
  rw [←total_log]
  have a : ∑ p ∈ s ∩ support d, localLog d p = ∑ p ∈ s, localLog d p := by
    apply sum_subset inter_subset_left
    intro p hp ne
    have z : d.factorization p.val = 0 := by
      by_contra h
      exact ne (mem_inter.mpr ⟨hp,mem_subtype.mpr
        (by rw [← Nat.support_factorization];exact Finsupp.mem_support_iff.mpr h)⟩)
    simp [localLog,z]
  rw [←a]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_prime p).le)

theorem all_steps {I J G R : Type} [AddCommGroup G] [Finite G]
    [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]
    (g : Gluing I J G) {u w : R → Prop} {n : ℕ} {v : Matrix R (Fin n) ℤ} (h : Full u w v) :
    g.loss u w v = ∑ p ∈ support (g.totalIndex u w v),
      ((∑ i, ((g.jump u w v i).factorization p.val : ℝ)) / size I J) * log p.val := by
  rw [Gluing.loss,← total_log,Finset.sum_div]
  apply sum_congr rfl
  intro p _
  rw [localLog,Gluing.totalIndex,Nat.factorization_prod
    (fun i _ => (g.step_pos u w v h i).ne'),_root_.sum_apply, Nat.cast_sum]
  ring

theorem partial_depth (h : Valid B r x) (p : Prime) (k : ℕ) :
    (∑ i ∈ range k, x (p,i)) ≤ (order B x).factorization p.val := by
  rw [order,value_cost]
  let t : Query → ℕ := fun q => if q.1 = p then x q else 0
  have a : ∑ q ∈ takes p k, t q = ∑ i ∈ range k, x (p,i) := by
    rw [takes,sum_image (show Set.InjOn (fun j => (p,j)) _ from fun _ _ _ _ e => congrArg Prod.snd e)]
    simp [t]
  rw [← a]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁:=grid B) (s₂:=takes p k))
     (f:=t) (fun _ _ _ => Nat.zero_le _))
  exact (sum_subset subset_union_left (fun i _ hi => by simp [t,h.outside hi])).ge

theorem complete_depth (h : Valid B r x) (p : Prime) :
    (order B x).factorization p.val = ∑ i ∈ range B, x (p,i) := by
  apply le_antisymm _ (partial_depth h p B)
  rw [order,value_cost,←sum_filter]
  have a : ∑ q ∈ takes p B, x q = ∑ i ∈ range B, x (p,i) := by
    rw [takes,sum_image (show Set.InjOn (fun j => (p,j)) _ from fun _ _ _ _ e => congrArg Prod.snd e)]
  rw [←a]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro q hq
  obtain ⟨e,k⟩ := mem_filter.mp hq
  exact (mem_takes _ _ _).mpr ⟨k,mem_range.mp (mem_product.mp (mem_filter.mp e).1).2⟩

end SmithEntropy.Escape
