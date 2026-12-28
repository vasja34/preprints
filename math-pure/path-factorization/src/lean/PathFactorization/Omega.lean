module

public import PathFactorization.Budget

/-! From local transport of two given paths to the original numerical marking.
No free choice of the original or the enlarged set occurs in these results. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Table
open scoped Classical NNReal

variable (B : GaussianGeometry ℚ)

/-- Pair transport on a finite alphabet. The first hypothesis is the entropy
comparison for arbitrary signed paths. The second is the common-chain reading
for scores recoded onto a specified target grid. -/
structure TransportLaw : Prop where
  compare : ∀ {I : Support} {X : Type} [Fintype X] (A : Alphabet I X)
    (x y : Label) (P R : Chain X), x.IsFiltrationOn I → y.IsFiltrationOn I →
    A.carries P x → A.carries R y →
    ∃ T : Table, T.Represents P R ∧ T.energy ≤ dist (B.F x) (B.F y)^2 ∧
      ∀ S : Finset ℝ, S.Nonempty → Captures R S →
        Nonempty (Charts T (B.F y) (B.F x) S.card)

def larger_budget {T : Table} {x z : B.M.F} {m n : ℕ} (h : m ≤ n)
    (C : Charts T x z m) : Charts T x z n :=
  {C with small := C.small.trans h}

theorem local_tables (D : TransportLaw B) (I : Support) : LocalTables B I := by
  intro P R hp hr
  obtain ⟨T,ht,he,hc⟩ := D.compare (Alphabet.usual I) _ _ P R
    (extend_on hp) (extend_on hr) Alphabet.carries_extend Alphabet.carries_extend
  obtain ⟨C⟩ := hc (budget R) (Finset.insert_nonempty _ _) (original_budget hr)
  exact ⟨T,ht,he,⟨larger_budget B (budget_count hr) C⟩⟩

theorem carries_on {I : Support} {X : Type} {A : Alphabet I X} {P : Chain X}
    {x : Label} (hx : x.IsFinitelySupportedFiltration) (h : A.carries P x) :
    x.IsFiltrationOn I := by
  obtain ⟨J,hx⟩ := hx
  refine ⟨hx.mono,hx.finite,hx.left,hx.low,hx.high,?_,?_⟩
  · intro t ht a b hab
    rw [h,(A.exact _ _).mpr hab]
    exact ⟨(P t).refl _,fun h' => False.elim (ht.not_ge h')⟩
  · intro t ht
    refine le_antisymm (le_inf le_sup_left (fun a b hab => ((h t a b).mp hab).2 ht)) ?_
    have h₁ : x.restrict I t ≤ Setoid.comap A.read (P t) :=
      sup_le (fun a b hab => ((h t a b).mp hab).1)
        (fun a b hab => by rw [Setoid.comap_rel,(A.exact _ _).mpr hab])
    exact fun a b hab => (h t a b).mpr ⟨h₁ hab.1,fun _ => hab.2⟩

theorem copy_for_mark (D : TransportLaw B) (I : Support) (z : B.M.F) (hz : z ∈ allMarks B) :
    ∃ (g : renamingGroup MixedAlphabetIndex) (S : Support), Disjoint S I ∧ Renaming g.val S ∧
      Nonempty (CopyData (letters I) (original B I) z (B.actFiltration g z)) := by
  obtain ⟨x,⟨R,hx⟩,rfl⟩ := hz
  let J := R \ I
  have hd : Disjoint I J := Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
  have hx' := hx.elim_condition_mono_finite (show R ⊆ I ∪ J by
    intro i hi
    by_cases h : i ∈ I
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,h⟩))
  let A := (Alphabet.usual I).combine (Alphabet.usual J) hd
  obtain ⟨P,hp,hu⟩ := A.produces hx'
  obtain ⟨K,C,g,S,hs,hg,hl,hr⟩ := fresh_copy (Alphabet.usual I) (Alphabet.usual J) hd hu
  have hadm : x.IsFinitelySupportedFiltration := ⟨R,hx⟩
  obtain ⟨T,ht,he,_⟩ := D.compare C x (x.move g.val) _ _
    (carries_on hadm hl) (carries_on (hadm.move g.property) hr) hl hr
  let P₀ := sectionChain P
  let y := fun w => extend I (P₀ w)
  have hy (w) : (y w).IsFiltrationOn I := extend_on (section_stair hp w)
  have hv (w) : ∃ U : Table, U.Represents P (lifted (P₀ w) (Word J)) ∧
      Nonempty (Charts U (B.F (y w)) (B.F x) (letters I)) := by
    have ht' := Alphabet.carries_lifted (Alphabet.usual I) (Alphabet.usual J)
      (Alphabet.carries_extend (P := P₀ w)) hd
    obtain ⟨U,hU,_,hc⟩ := D.compare A x (y w) _ _ hx'
      ((hy w).elim_condition_mono_finite Finset.subset_union_left) hu ht'
    have hh := section_stair hp w
    obtain ⟨ch⟩ := hc (budget (P₀ w)) (Finset.insert_nonempty _ _) (lifted_budget hh)
    exact ⟨U,hU,⟨larger_budget B (budget_count hh) ch⟩⟩
  choose U hU hC using hv
  refine ⟨g,S,hs,hg,?_⟩
  rw [B.move_identity g hadm]
  exact ⟨{X := Word I, W := Word J, letters := rfl, chain := P, restrict := fun w => B.F (y w),
          supported := fun w => ⟨_,hy w,rfl⟩, joint := T, single := U,law := ht,entropic := he,
          lawSection := hU, charts := fun w => Classical.choice (hC w)}⟩

theorem actual_block (D : TransportLaw B) (I : Support) :
    Block (letters I) (original B I) (allMarks B) where
  included := original_included B I
  closed := closed_original B I (local_tables B D I)
  copies z hz := by
    obtain ⟨g,S,hs,hg,h⟩ := copy_for_mark B D I z hz
    exact ⟨_,renaming_fixes B g hg hs,h⟩

def Invariant (I : Support) (u : B.M.F) : Prop :=
  ∀ (g : renamingGroup MixedAlphabetIndex) S, Disjoint S I → Renaming g.val S → B.actFiltration g u = u

theorem independent_closure (D : TransportLaw B) (I : Support) (u : B.M.F) (h : Invariant B I u) :
    u ∈ closure (allMarks B) ↔ u ∈ original B I := by
  apply fixed_closure (actual_block B D I)
  intro z hz
  obtain ⟨g,S,hs,hg,hc⟩ := copy_for_mark B D I z hz
  exact ⟨_,renaming_fixes B g hg hs,h g S hs hg,hc⟩

end PathFactorization
