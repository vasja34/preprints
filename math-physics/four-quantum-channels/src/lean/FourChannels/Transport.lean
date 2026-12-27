module

public import FourChannels.Questions

@[expose] public section
noncomputable section

/-! Evaluate the renaming action at the numerical witness constructed by
AbsoluteShtuka.Construction.omega. All places use that very same witness. -/

namespace FourChannels.Marked
open ArithmeticProofFramework Equiv AbsoluteShtuka
open FiniteMassSubmoduleSystem

variable {r k : ℕ}

abbrev step (E : Setoid (Words r k)) (a : ℝ) := (witness.F (path E)).step a

structure Transport (p : Perm (Words r k)) (g : renamingGroup Index) : Prop where
  support : Renaming g.val (block r k)
  words : ∀ ω, read r k (g.val ω) = p (read r k ω)
  questions : ∀ E, PartitionPath.move g.val (path E) = path (moved p E)
  general : ∀ E a, (witness.act.hom g).app Unit (step E a) = step (moved p E) a
  localImage : ∀ E a (ℓ : Nat.Primes),
    (witness.localAct ℓ).app g (witness.realize ℓ (step E a)) =
      witness.realize ℓ (step (moved p E) a)
  special : ∀ E a (ℓ : Nat.Primes),
    ((witness.res ℓ).act.hom g).app Unit (witness.red ℓ (step E a)) =
      witness.red ℓ (step (moved p E) a)
  specialStep : ∀ E a (ℓ : Nat.Primes),
    witness.red ℓ (step (moved p E) a) = ((witness.res ℓ).F (path (moved p E))).step a
  ranks : ∀ E a (ℓ : Nat.Primes),
    rank (M := witness.M) (step (moved p E) a) = rank (M := witness.M) (step E a) ∧
    (witness.pl ℓ).T.localRank (witness.realize ℓ (step (moved p E) a)) =
      rank (M := witness.M) (step E a) ∧
    rank (M := (witness.res ℓ).M) (witness.red ℓ (step (moved p E) a)) =
      rank (M := witness.M) (step E a)

theorem transport (p : Perm (Words r k)) : Transport p (global p) := by
  have gen (E : Setoid (Words r k)) (a : ℝ) :
      (witness.act.hom (global p)).app Unit (step E a) = step (moved p E) a := by
    rw [step,witness.act_step_eq_step_move (global p) (path E) a ⟨_,valid E⟩,
       show PartitionPath.move (global p).val (path E) = _ from path_move p E]
  refine ⟨renames p,read_lift p,path_move p,gen,?_,?_,?_,?_⟩
  · intro E a ℓ
    rw [witness.localAct_realize,gen]
  · intro E a ℓ
    rw [← witness.red_act,gen]
  · intro E a ℓ
    exact witness.red_step_F ℓ _ a ⟨_,valid _⟩
  · intro E a ℓ
    have v := witness.rank_act (global p) Unit (step E a)
    rw [gen] at v
    exact ⟨v, (witness.isPure_and_localRank_eq_rank ℓ _).2.trans v,
      (witness.rank_red ℓ _).trans v⟩

theorem one_witness :
    Laws.Arithmetic (Laws.forget witness) ∧ ImageRanks witness ∧
      ∀ r k (p : Perm (Words r k)), ∃! g, Transport p g := by
  refine ⟨arithmetic, image_ranks,fun _ _ p => ⟨global p, transport p, fun g h => ?_⟩⟩
  exact Subtype.ext (lift_unique g.val h.support p h.words)

/-- The lifted condition uses only the action on named outcomes.
It makes no reference to a complex algebra in the special fibre. -/
def Respects (T : Table (Fin (r+2))) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ g : localGroup r k, Covariant (power T k) (induced g)

theorem respects_iff {T : Table (Fin (r+2))} : Respects T ↔ Universal T := by
  constructor
  · intro h k hk p
    have e : induced (supported p) = p := (actionIso r k).left_inv p
    rw [← e]
    exact h k hk _
  · exact fun h k hk _ => h _ hk _

def chartShift (r : ℕ) := tick (r+2)

def shiftOnSamples (r : ℕ) : localGroup r (depth (r+2)) := supported (chartShift r)

theorem marked_classification {T : Table (Fin (r+2))} (h : Channel T) :
    Transport (chartShift r) (global (chartShift r)) ∧
    (Covariant (power T (depth (r+2))) (induced (shiftOnSamples r)) ↔ Respects T) ∧
    (Respects T ↔ Listed T) := by
  have hd : 2 ≤ r+2 := by omega
  have e : induced (shiftOnSamples r) = tick (r+2) := (actionIso r _).left_inv _
  rw [e, respects_iff]
  exact ⟨transport _,cyclic_iff_all hd h,(cyclic_iff_all hd h).symm.trans (cyclic_iff_four hd h)⟩

end FourChannels.Marked
