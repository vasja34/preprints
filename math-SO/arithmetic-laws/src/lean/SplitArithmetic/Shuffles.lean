import SplitArithmetic.Order
import SplitArithmetic.Rules

/-! A restricted source of operations. No negative number of pieces is
required to perform an integer combination on the quotient. -/
namespace SplitArithmetic
open Matrix
variable {ι : Type} {r : ι → ι × ι} {v : ι → Plane} {T : Op}

def follows (r : ι → ι × ι) (f : ι → ι) :=
  ∀ i, r (f i) = (f (r i).1,f (r i).2) ∨ r (f i) = (f (r i).2,f (r i).1)

def shuffle (r : ι → ι × ι) (v : ι → Plane) (T : Op) :=
  ∃ f, Function.Bijective f ∧ follows r f ∧ ∀ i, act T (v i) = v (f i)

def turns (r : ι → ι × ι) (v : ι → Plane) (T : Op) :=
  shuffle r v T ∧ compose T T ≠ scalar 1

inductive FromTurns (r : ι → ι × ι) (v : ι → Plane) : Op → Prop
  | integer (n : ℤ) : FromTurns r v (scalar n)
  | turn {T : Op} (h : turns r v T) : FromTurns r v T
  | add {A B} (a : FromTurns r v A) (b : FromTurns r v B) :
      FromTurns r v ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩
  | multiply {A B} (a : FromTurns r v A) (b : FromTurns r v B) :
      FromTurns r v (compose A B)

theorem turn_order {S : Op} (u : turns r v S)
    (a : ∀ A, turns r v A → Generated S A) : FromTurns r v T ↔ Generated S T := by
  constructor
  · intro h
    induction h with
    | integer n => exact .constantMap n
    | turn g => exact a _ g
    | add _ _ h k => exact .add h k
    | multiply _ _ h k => exact .multiply h k
  intro h
  induction h with
  | constantMap n => exact .integer n
  | generator => exact .turn u
  | add _ _ h k => exact .add h k
  | multiply _ _ h k => exact .multiply h k

variable [DecidableEq ι] [Fintype ι]

theorem relabel {f : ι → ι} (g : follows r f) (a : ∀ i, act T (v i) = v (f i)) :
    ∃ M : ArrayZ ι, Legal M ∧ M * fork r = fork r * M ∧
      ∀ z, (weights v) (M *ᵥ z) = act T (weights v z) := by
  let m := weights (fun i => piece (f i))
  let M := LinearMap.toMatrix' m
  have e (j : ι) : M *ᵥ piece j = piece (f j) := by
    rw [show M = LinearMap.toMatrix' m from rfl,LinearMap.toMatrix'_mulVec]
    exact weights_single _ _
  refine ⟨M,?_,?_,?_⟩
  · intro i
    rw [show M.col i = piece (f i) from (mulVec_single_one _ _).symm.trans (e i)]
    exact piece_bag _
  · have h : M.mulVecLin ∘ₗ (fork r).mulVecLin = (fork r).mulVecLin ∘ₗ M.mulVecLin := by
      apply linear_columns
      intro i
      simp only [LinearMap.comp_apply,mulVecLin_apply,fork_step,mulVec_add,e]
      rcases g i with p|p
      · rw [p]
      rw [p,add_comm]
    apply commutes_at_once.mp
    exact fun z _ => LinearMap.congr_fun h z
  have x : weights v ∘ₗ M.mulVecLin = linear T ∘ₗ weights v := by
    apply linear_columns
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,mulVecLin_apply,e,weights_single,weights_single]
    exact (a i).symm
  exact fun z => LinearMap.congr_fun x z

theorem raw_shuffle (g : shuffle r v T) : Strict (fork r) (weights v) (act T) := by
  obtain ⟨_,_,f,a⟩ := g
  obtain ⟨M,p,l,u⟩ := relabel f a
  exact ⟨M,p,commutes_at_once.mpr l,fun z _ => u z⟩

variable [Nonempty ι] {P : ArrayZ ι} {q : Label ι}

theorem strict_combinations (p : Sheet P) (c : Chart P q) (g : Strict P q (act T))
    {S : Op} (u : Generated T S) : Strict P q (act S) := by
  obtain ⟨r,s,rfl⟩ := normal_form.mp u
  obtain ⟨M,_,e,a⟩ := extends_signed p c g
  have f : (r • (1:ArrayZ ι) + s • M)*P = P*(r • (1:ArrayZ ι) + s • M) := by
    rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,e,
      one_mul,mul_one]
  obtain ⟨N,b,d,h⟩ := repair p q.toAddMonoidHom c.respects f
  refine ⟨N,positive_legal b,commutes_at_once.mpr d,fun z _ => (h z).trans ?_⟩
  rw [add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,act_mix]
  change q _ = _
  rw [map_add,map_zsmul,map_zsmul,a]

end SplitArithmetic
