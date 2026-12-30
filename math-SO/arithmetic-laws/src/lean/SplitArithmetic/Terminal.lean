import SplitArithmetic.Blueprint

/-! Removing the chains leaves precisely the kernel generators,
plus uniquely determined values at returning names. -/
namespace SplitArithmetic.Build
open Module
variable {ρ κ G A : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]
  {h : ℕ} [AddCommGroup G] [AddCommGroup A] {P : Scheme ρ κ h}
  {W : ρ → Col (ρ ⊕ κ)} {V : Col κ →ₗ[ℤ] Col (ρ ⊕ κ)} {U : Col (ρ ⊕ κ)}

def offset (U : Col (ρ ⊕ κ)) (W : ρ → Col (ρ ⊕ κ)) : Option ρ → Col (ρ ⊕ κ)
  | none => -U
  | some i => W i - U

omit [Fintype ρ] [Fintype κ] in
theorem terminal {q : Col (ρ ⊕ κ) →ₗ[ℤ] G} (k : V.range = q.ker)
    (t : installs P W V U) (j : Option (ρ ⊕ κ)) :
    q (offset U W (P.target j)) + q (P.total j) = 0 := by
  rw [t.1,t.2 j,← map_add]
  rcases j with _|(i|i)
  · simp [dest,offset,shift]
  · rw [dest,offset,shift,show W i-U+(U + -W i) = 0 by abel,map_zero]
  rw [dest,offset,shift,neg_add_cancel_left]
  exact LinearMap.mem_ker.mp (show V (piece i) ∈ q.ker from k ▸ LinearMap.mem_range_self _ _)

theorem remember (t : installs P W V U) {g : P.Reading A} (e : P.closed_form g) :
    (∀ i, P.readQ g (V (piece i)) = 0) ∧
    (∀ x, P.readQ g (offset U W x) = P.readR g x) := by
  have z := e.2 none
  rw [t.1,t.2,dest,shift,add_zero] at z
  constructor
  · intro i
    have a := e.2 (some (.inr i))
    rw [t.1,t.2,dest,shift,map_add,← add_assoc,z,zero_add] at a
    exact a
  rintro (_|i)
  · rw [offset,map_neg,eq_comm]
    exact eq_neg_of_add_eq_zero_left z
  have a := e.2 (some (.inl i))
  rw [t.1,t.2,dest,shift] at a
  rw [offset,show W i-U = -(U + -W i) by abel,map_neg,eq_comm]
  exact eq_neg_of_add_eq_zero_left a

variable [Nonempty (ρ ⊕ κ)]

theorem identify {q : Col (ρ ⊕ κ) →ₗ[ℤ] G} (v : Function.Surjective q)
    (k : V.range = q.ker) (t : installs P W V U) :
    ∃ f : P.Reading G, Presents P.matrix f ∧
      ∀ i, P.readR f (some i) - P.readR f none = q (W i) := by
  obtain ⟨f,s,r,c⟩ := Plan.extend q (fun x => q (offset U W x)) (terminal k t)
  refine ⟨f,?_,?_⟩
  · apply Plan.realizes_group (Plan.assemble c) (by rw [s];exact v)
    let g := project P.matrix
    have e : P.closed_form g := Plan.eliminate (P.quotient_reading)
    obtain ⟨u,o⟩ := remember t e
    obtain ⟨y,w⟩ := through V k v (P.readQ g) u
    refine ⟨y,Plan.compare c e ?_ ?_⟩
    · rw [s]
      exact w
    intro x
    rw [r]
    exact (w _).trans (o x)
  intro i
  rw [r]
  simp only [offset,map_sub,map_neg]
  abel

end SplitArithmetic.Build
