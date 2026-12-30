import SplitArithmetic.Rules
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank budget. A gain is an adjustable pair of opposite values
outside a set of names already seen. -/
namespace SplitArithmetic.Discovery
open Module Finset
variable {ι : Type} {r : ι → ι × ι}

def balanced (r : ι → ι × ι) (v : ι → ℚ) :=
  ∀ i, v i = v (r i).1 + v (r i).2

def silent (r : ι → ι × ι) (s : Finset ι) : Submodule ℚ (ι → ℚ) where
  carrier := {v | balanced r v ∧ ∀ i ∈ s, v i = 0}
  zero_mem' := ⟨by intro i; simp,by simp⟩
  add_mem' := by
    rintro f g ⟨h,m⟩ ⟨k,n⟩
    exact ⟨fun i => by simp only [Pi.add_apply,h i,k i];ring,
      fun i u => by simp [m i u,n i u]⟩
  smul_mem' := by
    rintro a f ⟨h,m⟩
    exact ⟨fun i => by simp only [Pi.smul_apply,smul_eq_mul,h i];ring,
      fun i u => by simp [m i u]⟩

def gain (r : ι → ι × ι) (s : Finset ι) (a : ι) :=
  ∃ v ∈ silent r s, v a ≠ 0

def blank (r : ι → ι × ι) (a : ι) :=
  ∀ v, balanced r v → v a = 0

def reaches (r : ι → ι × ι) :=
  ∀ S, ClosedUnder r S → (∃ i, S i) → ∀ j, S j

variable [DecidableEq ι] {s : Finset ι} {a b i : ι}

theorem forward (h : Sheet (fork r)) : reaches r := by
  intro S u g
  apply h.reach S g
  intro i j v e
  change 0 < piece (r j).1 i + piece (r j).2 i at e
  rw [piece_at,piece_at] at e
  obtain ⟨x,y⟩ := u j v
  split at e
  · exact ‹i = (r j).1›.symm ▸ x
  split at e
  · exact ‹i = (r j).2›.symm ▸ y
  norm_num at e

abbrev addTwo (s : Finset ι) (a b : ι) := insert a (insert b s)

def step (r : ι → ι × ι) (s : Finset ι) (i : ι) :=
  i ∈ s ∧ ((r i).1 ∉ s ∨ (r i).2 ∉ s)

theorem grows (h : a ∉ s ∨ b ∉ s) : s ⊂ addTwo s a b := by
  refine ⟨fun i v => by simp [addTwo,v],fun u => ?_⟩
  rcases h with m | m
  · exact m (u (by simp [addTwo]))
  exact m (u (by simp [addTwo]))

omit [DecidableEq ι] in
theorem tune (g : gain r s a) {v : ι → ℚ} (e : balanced r v) (x : ℚ) :
    ∃ w, balanced r w ∧ (∀ j ∈ s, w j = v j) ∧ w a = x := by
  obtain ⟨f,⟨p,z⟩,n⟩ := g
  let c := (x-v a)/f a
  refine ⟨fun j => v j + c*f j,fun j => ?_,fun j t => ?_,?_⟩
  all_goals dsimp only
  · rw [e j,p j];ring
  · rw [z j t];ring
  rw [show c*f a=x-v a from div_mul_cancel₀ _ n];ring

omit [DecidableEq ι] in
theorem fresh (u : i ∈ s) (g : gain r s (r i).1) :
    (r i).1 ∉ s ∧ (r i).2 ∉ s ∧ (r i).1 ≠ (r i).2 := by
  obtain ⟨f,⟨p,z⟩,n⟩ := g
  have h := p i
  rw [z i u] at h
  refine ⟨fun v => n (z _ v),fun v => n ?_,fun e => n ?_⟩
  · rw [z _ v] at h; linarith
  rw [← e] at h; linarith

theorem fixed_children (u : i ∈ s) (g : ¬ gain r s (r i).1) :
    silent r (addTwo s (r i).1 (r i).2) = silent r s := by
  ext f
  constructor
  · rintro ⟨v,w⟩
    exact ⟨v,fun j h => w j (by simp [addTwo,h])⟩
  rintro ⟨v,w⟩
  have h : f (r i).1 = 0 := by
    by_contra e
    exact g ⟨f,⟨v,w⟩,e⟩
  refine ⟨v,fun j hj => ?_⟩
  simp only [addTwo,mem_insert] at hj
  rcases hj with rfl|rfl|p
  · exact h
  · simpa [h] using ((v i).symm.trans (w i u))
  exact w _ p

variable [Fintype ι]

noncomputable def free (r : ι → ι × ι) (s : Finset ι) := finrank ℚ (silent r s)

theorem discover (h : reaches r) (v : s.Nonempty) (g : s ≠ univ) :
    ∃ i, step r s i := by
  by_contra! p
  have k : ClosedUnder r (· ∈ s) := by
    intro j x
    exact ⟨by by_contra e; exact p j ⟨x,Or.inl e⟩,
      by by_contra e; exact p j ⟨x,Or.inr e⟩⟩
  exact g (eq_univ_of_forall (h _ k v))

omit [DecidableEq ι] in
theorem done (r : ι → ι × ι) : free r univ = 0 := by
  have eq : silent r univ = ⊥ :=
    eq_bot_iff.mpr fun v h => show v = 0 from funext fun i => h.2 i (mem_univ i)
  simp [free,eq]

omit [DecidableEq ι] in
theorem one_condition {t : Finset ι}
    (e : ∀ v, v ∈ silent r s → v a = 0 → v ∈ silent r t) :
    free r s ≤ free r t + 1 := by
  let f : (ι → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj a
  have h : silent r s ⊓ f.ker ≤ silent r t := fun v g => e v g.1 g.2
  have l := Submodule.finrank_mono h
  have p := Submodule.finrank_sup_add_finrank_inf_eq (silent r s) f.ker
  have q := f.finrank_range_add_finrank_ker
  have z := (silent r s ⊔ f.ker).finrank_le
  have b : finrank ℚ f.range ≤ 1 := by simpa using f.range.finrank_le
  unfold free
  omega

theorem at_most_one (u : i ∈ s) :
    free r s ≤ free r (addTwo s (r i).1 (r i).2) + 1 := by
  apply one_condition (a := (r i).1)
  intro v h z
  refine ⟨h.1,fun j hj => ?_⟩
  simp only [addTwo,mem_insert] at hj
  rcases hj with rfl|rfl|p
  · exact z
  · simpa [z] using ((h.1 i).symm.trans (h.2 i u))
  exact h.2 _ p

omit [Fintype ι] in
theorem two_new (u : i ∈ s) (g : gain r s (r i).1) :
    (addTwo s (r i).1 (r i).2).card = s.card + 2 := by
  obtain ⟨a,b,c⟩ := fresh u g
  rw [addTwo,card_insert_of_notMem (by simp [a,c]),card_insert_of_notMem b]

end SplitArithmetic.Discovery
