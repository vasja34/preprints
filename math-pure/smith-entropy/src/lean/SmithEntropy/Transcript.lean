module

public import SmithEntropy.Certificate

@[expose] public section
noncomputable section

/-! A finite list of replies may be inconsistent. Construct the smallest candidate and decide if any alternative remains. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}

abbrev Transcript := Finset (Query × ℕ)

def Reads (s : Transcript) (x : Profile) := ∀ t ∈ s, x t.1 = t.2

def entries (s : Transcript) := s.image Prod.fst
def covered (s : Transcript) := s.biUnion (fun t => takes t.1.1 (t.1.2+1))

def extendsTo (q : Query) (t : Query × ℕ) := q.1 = t.1.1 ∧ q.2 ≤ t.1.2

open scoped Classical

def minimum (s : Transcript) (q : Query) :=
  s.sup (fun t => if extendsTo q t then t.2 else 0)

def Accept (B r : ℕ) (s : Transcript) : Prop :=
  Reads s (minimum s) ∧ (∀ t ∈ s, t.2 ≤ r) ∧ cost (minimum s) (covered s) ≤ B

variable {s : Transcript}

theorem Reads.agrees (h : Reads s x) :
    Reads s y ↔ ∀ i ∈ entries s, x i = y i := by
  constructor
  · intro a i hi
    obtain ⟨t,e,rfl⟩ := mem_image.mp hi
    exact (h _ e).trans (a _ e).symm
  · intro a t ht
    exact (a t.1 (mem_image.mpr ⟨_,ht,rfl⟩)).symm.trans (h _ ht)

theorem envelope_down (s : Transcript) (p : Prime) : Antitone (fun k => minimum s (p,k)) := by
  intro i j e
  unfold minimum
  apply Finset.sup_le
  intro t ht
  apply le_trans _ (le_sup (f:=fun t => if extendsTo (p,i) t then t.2 else 0) ht)
  by_cases a : extendsTo (p,j) t
  · have b : extendsTo (p,i) t := ⟨a.1,e.trans a.2⟩
    simp [a,b]
  · simp [a]

theorem envelope_le (h : Valid B r x) (a : Reads s x) : minimum s ≤ x := by
  intro q
  unfold minimum
  apply Finset.sup_le
  intro t ht
  split
  · rename_i e
    rw [←a _ ht]
    change x (t.1.1,t.1.2) ≤ x (q.1,q.2)
    rw [e.1]
    exact h.down _ e.2
  · exact Nat.zero_le _

theorem finite_envelope {q : Query} (a : q ∉ covered s) : minimum s q = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold minimum
  apply Finset.sup_le
  intro t ht
  have e : ¬ extendsTo q t := fun g => a (mem_biUnion.mpr
    ⟨t,ht,(mem_takes ..).mpr ⟨g.1,Nat.lt_succ_of_le g.2⟩⟩)
  simp [e]

theorem Accept.valid (h : Accept B r s) : Valid B r (minimum s) := by
  refine ⟨fun q => ?_,fun p _ _ e => envelope_down s p e,fun t =>
    (order_of_support (fun _ a => finite_envelope a) t).trans h.2.2⟩
  unfold minimum
  apply Finset.sup_le
  intro t ht
  split
  · exact h.2.1 _ ht
  · exact Nat.zero_le _

theorem accept_iff : Accept B r s ↔ ∃ x, Valid B r x ∧ Reads s x := by
  refine ⟨fun h => ⟨_,h.valid,h.1⟩,?_⟩
  rintro ⟨x,h,a⟩
  have le := envelope_le h a
  refine ⟨fun t ht => le_antisymm ((le _).trans (a _ ht).le) ?_,fun t ht =>
    (a _ ht).ge.trans (h.width _),(cost_inc le _).trans (h.budget _)⟩
  have b : extendsTo t.1 t := ⟨rfl,le_rfl⟩
  simpa [b,minimum] using Finset.le_sup (f:=fun i => if extendsTo t.1 i then i.2 else 0) ht

theorem unique_iff (h : Accept B r s) :
    (∃! x, Valid B r x ∧ Reads s x) ↔ certificate B r (minimum s) ⊆ entries s := by
  rw [← h.valid.certificate_iff]
  constructor
  · rintro ⟨x,_,u⟩ y g a
    exact (u _ ⟨h.valid,h.1⟩).trans (u _ ⟨g,h.1.agrees.mpr a⟩).symm
  · intro e
    exact ⟨_,⟨h.valid,h.1⟩,fun y a => (e y a.1 (h.1.agrees.mp a.2)).symm⟩

end SmithEntropy.Layers
