module

public import FourChannels.Marked

@[expose] public section
noncomputable section

namespace FourChannels.Marked
open ArithmeticProofFramework Equiv

variable {r k : ℕ}

@[instance_reducible] def question (E : Setoid (Words r k)) : SamplePartition Index := Setoid.comap (read r k) E

@[instance_reducible] def moved (p : Perm (Words r k)) (E : Setoid (Words r k)) :=
  Setoid.comap p.symm E

theorem on_block (E : Setoid (Words r k)) :
    (question E).IsSupportedOn (block r k) := by
  intro ω τ h
  change E (read r k ω) (read r k τ)
  rw [agree.mp h]

theorem pull_injective (r k : ℕ) : Function.Injective (@question r k) := by
  intro E F e
  apply Setoid.ext
  intro u v
  have b : E (read r k (point u)) (read r k (point v)) ↔
      F (read r k (point u)) (read r k (point v)) := by
    change question E (point u) (point v) ↔ question F (point u) (point v)
    rw [e]
  simpa using b

theorem all_questions (Y : SamplePartition Index) :
    Y.IsSupportedOn (block r k) ↔ ∃! E : Setoid (Words r k), question E = Y := by
  constructor
  · intro h
    let E := Setoid.comap (@point r k) Y
    have e : question E = Y := by
      apply Setoid.ext
      intro ω τ
      have hu : Y (point (read r k ω)) ω := h (agree.mpr (inhabit _))
      have hv : Y (point (read r k τ)) τ := h (agree.mpr (inhabit _))
      exact ⟨fun f => Y.trans (Y.symm hu) (Y.trans f hv),
        fun f => Y.trans hu (Y.trans f (Y.symm hv))⟩
    exact ⟨E,e,fun _ f => pull_injective _ _ (f.trans e.symm)⟩
  · rintro ⟨E,rfl,_⟩
    exact on_block E

theorem question_move (p : Perm (Words r k)) (E : Setoid (Words r k)) :
    SamplePartition.move (lift p) (question E) = question (moved p E) := by
  apply Setoid.ext
  intro ω τ
  change E (read r k (lift p.symm ω)) (read r k (lift p.symm τ)) ↔
    E (p.symm (read r k ω)) (p.symm (read r k τ))
  rw [read_lift,read_lift]

theorem same_entropy (p : Perm (Words r k)) (E : Setoid (Words r k)) :
    partitionEntropy (block r k) (question (moved p E)) = partitionEntropy (block r k) (question E) := by
  rw [← question_move]
  exact ((renames p).move_identity_restrict (on_block E)).2

@[instance_reducible] def path (E : Setoid (Words r k)) : PartitionPath Index := PartitionPath.F (question E)

theorem valid (E : Setoid (Words r k)) : (path E).IsFiltrationOn (block r k) :=
  PartitionPath.zero_le_one_move (on_block E)

theorem at_one (E : Setoid (Words r k)) : path E 1 = question E := by
  simp [path,PartitionPath.F]

theorem path_move (p : Perm (Words r k)) (E : Setoid (Words r k)) :
    PartitionPath.move (lift p) (path E) = path (moved p E) := by
  funext t
  unfold PartitionPath.move path PartitionPath.F
  split_ifs
  · apply Setoid.ext
    intro ω τ
    change (lift p).symm ω = (lift p).symm τ ↔ ω = τ
    exact (lift p).symm.injective.eq_iff
  · exact question_move p E
  · apply Setoid.ext
    exact fun _ _ => Iff.rfl

def bitMove : Perm (Words 0 3) := tick 2

@[instance_reducible] def leading : Setoid (Words 0 3) := Setoid.ker fun w => w 0

/-- The move genuinely changes a finite question even though it preserves entropy. -/
theorem carry_changes_question :
    moved (bitMove) leading ≠ leading ∧
    PartitionPath.move (lift (bitMove)) (path leading) ≠ path leading := by
  let a : Words 0 3 := ![0,0,0]
  let b : Words 0 3 := ![0,1,1]
  have f : leading a b := by change a 0 = b 0; rfl
  have e : ¬ leading (bitMove a) (bitMove b) := by
    change bitMove a 0 ≠ bitMove b 0
    dsimp only [a,b]
    decide
  have hn : moved (bitMove) leading ≠ leading := by
    intro h
    apply e
    rw [← h]
    change leading ((bitMove).symm (bitMove a)) ((bitMove).symm (bitMove b))
    simpa using f
  refine ⟨hn,fun h => hn ?_⟩
  rw [path_move] at h
  apply pull_injective 0 3
  simpa only [at_one] using congrFun h 1

end FourChannels.Marked
