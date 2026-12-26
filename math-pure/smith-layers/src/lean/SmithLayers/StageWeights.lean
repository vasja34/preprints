module

public import SmithLayers.Normalization
public import SmithLayers.NamedStep

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

open AbsoluteShtuka.Laws
set_option synthInstance.maxSize 512
variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)
  {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

include h

theorem same_repeated (a : 1 ≤ n) (S : D.q.M.Sub I) (k : ℕ) :
    full D p (amp I (total n)) (copies _ S) = full D p (amp I (cut n plain)) (copies _ S) ∧
    cost D p k (amp I (total n)) (copies _ S) = cost D p k (amp I (cut n plain)) (copies _ S) ∧
    gap D p (amp I (total n)) (copies _ S) = gap D p (amp I (cut n plain)) (copies _ S) := by
  classical
  obtain ⟨f,c,g⟩ := smith_repeated h p S (ambient_smith a) k
  obtain ⟨t,u,v⟩ := smith_repeated h p S (cut_smith a) k
  rw [f,c,g,t,u,v,Finset.card_filter,Finset.card_filter]
  simp only [Fintype.sum_sum_type,padded,Sum.elim_inl,Sum.elim_inr,
    padicValInt.one,padicValInt.zero,_root_.min_zero,lt_self_iff_false, ↓reduceIte,
    Finset.sum_const_zero,zero_add,true_and]
  rfl

def normalized (D : Data) (n : ℕ) (p : Nat.Primes) :=
  (full D p (amp Unit (total n)) (copies _ ⊤)).toReal / Fintype.card (HeavyWord n)

theorem per_copy (a : 1 ≤ n) : normalized D n p = average n p := by
  classical
  rw [normalized,full_from_diagonal h p ⊤ (ambient_smith a),top_mass h,
    Fintype.card_unit,Nat.cast_one,mul_one,ENNReal.toReal_natCast]
  rfl

open Filter Topology in
theorem uniform_arithmetic : Tendsto (fun n => ⨆ p, normalized D n p) atTop (𝓝 0) := by
  apply uniform_loss.congr'
  filter_upwards [eventually_ge_atTop 1] with n m
  exact congrArg iSup (funext fun p => (per_copy h p m).symm)

end SmithLayers.Tensor
