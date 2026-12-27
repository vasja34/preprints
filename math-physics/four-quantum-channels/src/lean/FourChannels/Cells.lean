module

public import FourChannels.Joint
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.Restrict

@[expose] public section
noncomputable section

/-! Bridge the numerical reading to the actual counts used in the worked example. -/
namespace FourChannels.Marked
open ArithmeticProofFramework ContinuousDifferentiableCondition RenamingMemFinsetImageTheory

variable {r k : ℕ}

def wordEquiv (r k : ℕ) : SizeCarrierRestrict (block r k) ≃ Words r k where
  toFun a := read r k (extendByZero (block r k) a)
  invFun w := restrictImpl (block r k) (point w)
  left_inv a := by
    apply (show coordinatePartition (block r k) (point (read r k (extendByZero (block r k) a)))
        (extendByZero (block r k) a) from agree.mpr (inhabit _)) |>.trans
    exact restrict_eq_a _
  right_inv w := (agree.mp (valuation_bound_restrict (point w))).trans (inhabit w)

def grouped {W : Type} [DecidableEq W] (s : Finset W) (x : W) : Option W :=
  if x ∈ s then some x else none

theorem group_entropy (u v : Words r k) : entropy (both u v) = H (grouped {u,v}) := by
  rw [entropy,size_gt_quotient,← unfold_card_congr_eq (wordEquiv r k) (grouped {u,v})]
  apply le_antisymm_unfold_eq
  intro x y
  rw [Quotient.eq]
  change grouped {u,v} ((wordEquiv r k) x) = grouped {u,v} ((wordEquiv r k) y) ↔
    both u v ((wordEquiv r k) x) ((wordEquiv r k) y)
  rw [both_iff]
  generalize (wordEquiv r k) x = a
  generalize (wordEquiv r k) y = b
  by_cases e : a = b
  · simp [e]
  have p (w : Words r k) : (a = w ↔ b = w) ↔ a ≠ w ∧ b ≠ w := by grind
  rw [p,p]
  by_cases f : a ∈ ({u,v} : Finset (Words r k)) <;>
    by_cases g : b ∈ ({u,v} : Finset (Words r k)) <;>
    simp [grouped,f,g,e] <;> simp at f g <;> grind

def cellEntropy (m n : ℕ) :=
  n * Real.negMulLog (1 / (m : ℝ)) + Real.negMulLog (((m-n : ℕ) : ℝ) / m)

theorem group_counts {W : Type} [Fintype W] [DecidableEq W] (s : Finset W) {z : W} (hz : z ∉ s) :
    H (grouped s) = cellEntropy (Fintype.card W) s.card := by
  classical
  have entries [DecidableEq (Option W)] : Finset.univ.image (grouped s) = insert none (s.image some) := by
    ext a
    cases a with
    | none =>
      exact iff_of_true (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,by simp [grouped,hz]⟩)
        (Finset.mem_insert_self _ _)
    | some x =>
      simp [grouped,ite_eq_iff]
  have rest (q : DecidablePred (fun x => grouped s x = none)) :
      @Finset.filter W (fun x => grouped s x = none) q Finset.univ = sᶜ := by
    ext x; simp [grouped]
  have single (i : W) (hi : i ∈ s) (q : DecidablePred (fun x => grouped s x = some i)) :
      @Finset.filter W (fun x => grouped s x = some i) q Finset.univ = {i} := by
    ext x
    simp [grouped,ite_eq_iff]
    grind
  unfold H cellEntropy
  let : DecidableEq (Option W) := fun a b => Classical.propDecidable (a = b)
  rw [entries,Finset.sum_insert (by simp),Finset.sum_image (by exact Option.some_injective _ |>.injOn)]
  rw [add_comm]
  congr 1
  · trans ∑ _i ∈ s, Real.negMulLog (1 / (Fintype.card W : ℝ))
    · exact Finset.sum_congr rfl fun i hi => by simp [degreeOfEqMinpoly,single i hi]
    · simp
  · simp [degreeOfEqMinpoly,rest,Finset.card_compl]

theorem joint_entropy (h : 3 ≤ Fintype.card (Words r k)) (u v : Words r k) :
    entropy (both u v) = cellEntropy (Fintype.card (Words r k)) (if u = v then 1 else 2) := by
  obtain ⟨z,hu,hv⟩ := third_word h u v
  have e : z ∉ ({u,v} : Finset (Words r k)) := by simp [hu,hv]
  rw [group_entropy,group_counts _ e]
  by_cases f : u = v <;> simp [f]

theorem rank_from_cells (h : 3 ≤ Fintype.card (Words r k)) (ℓ : Nat.Primes) (t : ℝ)
    (u v : Words r k) :
    probe ℓ t u v = 1 - ProbabilityTheory.cdf normal
      (t / Real.sqrt (cellEntropy (Fintype.card (Words r k)) (if u = v then 1 else 2))) := by
  rw [probe,calibrated ℓ t (both_nontrivial h u v),← joint_entropy h u v,← norm_sq,
    Real.sqrt_sq (strictly_positive (both_nontrivial h u v)).le]

end FourChannels.Marked
