module

public import FiniteMarks.Bands

@[expose] public section
noncomputable section
namespace FiniteMarks

open Set

variable {H : Type*}

def reaches (s : H) (stop : H → Prop) (next : H → ℝ → H) (h : H) : Prop :=
  ∀ S : Set H, s ∈ S → (∀ a ∈ S, ¬stop a → ∀ t, next a t ∈ S) → h ∈ S

def halts (s : H) (stop : H → Prop) (next : H → ℝ → H) (P : H → Set Cube) :=
  ∀ a : ℕ → H, a 0 = s →
    (∀ i, ¬stop (a i) ∧ ∃ t, a (i+1) = next (a i) t) →
    ¬∃ x : Cube, ∀ i, x ∈ P (a i)

theorem terminal (s : H) (stop : H → Prop) (next : H → ℝ → H) (P : H → Set Cube)
    (q : H → Cube → ℝ)
    (start : P s = univ) (regular : ∀ h, ¬stop h → ContinuousOn (q h) (P h))
    (branch : ∀ h, ¬stop h → ∀ t, P (next h t) = fibre (P h) (q h) t)
    (finite : halts s stop next P)
    (brouwer : finiteFixedPoint) :
    ∃ h, reaches s stop next h ∧ stop h ∧ ∃ m, tailFull (P h) m := by
  classical
  let Good := {h : H | reaches s stop next h ∧ IsCompact (P h) ∧ ∃ m, essential (P h) m}
  have root : s ∈ Good :=
    ⟨fun _ hs _ => hs, by rw [start]; exact isCompact_univ, ⟨0, by rw [start]; exact cube_start brouwer⟩⟩
  by_contra none
  have live (h : ↥Good) : ¬ stop h.val := by
    intro hs
    obtain ⟨m,hm⟩ := h.property.2.2
    exact none ⟨h.val,h.property.1,hs,m,projection h.property.2.1 hm⟩
  have step (h : ↥Good) : ∃ b : ↥Good, (∃ t, b.val = next h.val t) ∧ P b.val ⊆ P h.val := by
    obtain ⟨m,hm⟩ := h.property.2.2
    obtain ⟨t,n,_,compact,ess⟩ := keep_tail h.property.2.1 hm (regular h.val (live h))
    have reach : reaches s stop next (next h.val t) :=
      fun S startS succS => succS h.val (h.property.1 S startS succS) (live h) t
    have e := branch h.val (live h) t
    have b : next h.val t ∈ Good := ⟨reach, by rw [e]; exact compact, n, by rw [e]; exact ess⟩
    exact ⟨⟨_,b⟩,⟨t,rfl⟩, show P (next h.val t) ⊆ P h.val from
      by rw [e]; exact inter_subset_left⟩
  choose advance edge below using step
  let walk : ℕ → ↥Good := Nat.rec ⟨s,root⟩ (fun _ h => advance h)
  let a := fun i => (walk i).val
  have compact (i : ℕ) : IsCompact (P (a i)) := (walk i).property.2.1
  have present (i : ℕ) : (P (a i)).Nonempty := by
    obtain ⟨_,e⟩ := (walk i).property.2.2
    exact essential_nonempty e
  obtain ⟨x,xh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => P (a i)) (fun i => below (walk i)) present (compact 0) (fun i => (compact i).isClosed)
  exact finite a rfl (fun i => ⟨live (walk i), edge (walk i)⟩) ⟨x,mem_iInter.mp xh⟩

theorem impossible (s : H) (stop : H → Prop) (next : H → ℝ → H) (P : H → Set Cube)
    (q : H → Cube → ℝ) (answer : H → Prop)
    (start : P s = univ) (regular : ∀ h, ¬stop h → ContinuousOn (q h) (P h))
    (branch : ∀ h, ¬stop h → ∀ t, P (next h t) = fibre (P h) (q h) t)
    (finite : halts s stop next P) (brouwer : finiteFixedPoint)
    (correct : ∀ h, reaches s stop next h → stop h → ∀ x ∈ P h,
        answer h ↔ finiteLight x) : False := by
  obtain ⟨h,r,st,_,full⟩ := terminal s stop next P q start regular branch finite brouwer
  obtain ⟨⟨x,hx,px⟩,⟨y,hy,py⟩⟩ := opposite_answers full
  exact py ((correct h r st y hy).mp ((correct h r st x hx).mpr px))

end FiniteMarks
