import SplitArithmetic.Eliminate

/-! An assignment on letters and ends, extended by the forced suffix sums. -/
namespace SplitArithmetic.Build.Plan
open Finset
variable {Q R A G : Type} [DecidableEq Q] [DecidableEq R] {h : ℕ}
  [AddCommGroup A] [AddCommGroup G] {P : Plan Q R h} [Fintype Q]

theorem compare {f : P.Reading G} {g : P.Reading A} (u : P.closed_form f)
    (v : P.closed_form g) {y : G →ₗ[ℤ] A} (a : ∀ x, y (P.readQ f x) = P.readQ g x)
    (b : ∀ x, y (P.readR f x) = P.readR g x) (i : P.Names) :
    y (f (piece i)) = g (piece i) := by
  rcases i with i|(x|⟨j,k⟩)
  · simpa [readQ,weights_single,letter] using a (piece i)
  · exact b x
  have e : P.path j k.val = P.node j k := by rw [path,dite_eq_left k.isLt]
  change y (f (piece (P.node j k))) = g (piece (P.node j k))
  rw [← e,u.1,v.1,suffix,suffix,map_add,a,b]

variable [Fintype R]

theorem extend (l : Col Q →ₗ[ℤ] G) (r : R → G)
    (v : ∀ j, r (P.target j)+l (P.total j) = 0) :
    ∃ f : P.Reading G, P.readQ f = l ∧ P.readR f = r ∧ P.closed_form f := by
  let z : P.Names → G
    | .inl i => l (piece i)
    | .inr (.inl x) => r x
    | .inr (.inr ⟨j,k⟩) => r (P.target j) + l (pile ((P.word j).drop k.val))
  let f := weights z
  have a : P.readQ f = l := by
    apply linear_columns
    intro i
    rw [readQ,weights_single]
    exact weights_single z (P.letter i)
  have b : P.readR f = r := funext fun x => weights_single z (P.back x)
  refine ⟨f,a,b,fun j k => ?_,?_⟩
  · rw [suffix,a,b,show f (piece (P.path j k)) = z (P.path j k) from weights_single z _,path]
    split
    · rfl
    next u =>
      rw [List.drop_eq_nil_of_le (le_of_not_gt u)]
      simp [pile,back,z]
  rw [a,b]
  exact v

omit [Fintype R] in
theorem reading_onto {f : P.Reading G} (v : Function.Surjective (P.readQ f)) :
    Function.Surjective f := by
  intro y
  obtain ⟨x,rfl⟩ := v y
  exact by_labels (P.readQ f) f.range (fun i => ⟨piece (P.letter i),
    by rw [readQ,weights_single]⟩) x

theorem converts (f : P.Reading A) : P.obeys f ↔ (relations P.matrix).range ≤ f.ker := by
  have e (x : P.Names) :
      relations P.matrix (piece x) = piece x - block (P.children x) := by
    rw [relations_at,boundary,piece,Matrix.mulVec_single_one]
    rfl
  constructor
  · intro g
    have z : f ∘ₗ relations P.matrix = 0 := linear_columns fun i => by
      rw [LinearMap.comp_apply,e,map_sub,g i,sub_self]
      rfl
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun z x
  intro g i
  have a : f (relations P.matrix (piece i)) = 0 :=
    g (LinearMap.mem_range_self _ _)
  rwa [e,map_sub,sub_eq_zero] at a

theorem quotient_reading (P : Plan Q R h) : P.obeys (project P.matrix) := by
  rw [converts,project,Submodule.ker_mkQ]

theorem realizes_group {f : P.Reading G} (a : P.obeys f) (b : Function.Surjective (P.readQ f))
    (c : ∃ y, ∀ i, (y : G →ₗ[ℤ] _) (f (piece i)) = project P.matrix (piece i)) :
    Presents P.matrix f := by
  refine ⟨reading_onto b,le_antisymm ?_ ((converts _).mp a)⟩
  obtain ⟨y,u⟩ := c
  have e : y ∘ₗ f = project P.matrix := linear_columns u
  intro v t
  have z := LinearMap.congr_fun e v
  rw [LinearMap.comp_apply,LinearMap.mem_ker.mp t,map_zero] at z
  exact (Submodule.Quotient.mk_eq_zero _).mp z.symm

end SplitArithmetic.Build.Plan
