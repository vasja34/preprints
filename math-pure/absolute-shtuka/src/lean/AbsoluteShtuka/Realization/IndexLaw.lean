module

public import AbsoluteShtuka.Realization.FiniteMarks

@[expose] public section


/- Unpack the index axioms separately so that the packaged local and global
   types can be checked against the mathematical statement field by field. -/
noncomputable section
namespace AbsoluteShtuka.Realization.Spec
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem Filter Topology
open scoped ENNReal

structure Dimension {R : Type} [CommRing R] (M : SubmoduleSystem.{0} R)
    (δ : ∀ {i} [Fintype i], M.Sub i → M.Sub i → ℝ≥0∞) : Prop where
  D1 : ∀ {i} [Fintype i] (X Y : M.Sub i),
    (X ≤ Y → δ X Y = 0) ∧ δ X (X ⊓ Y) = δ X Y
  D2 : ∀ {i} [Fintype i] (X Y Z : M.Sub i), Z ≤ Y → Y ≤ X → δ X Z = δ X Y + δ Y Z
  D3 : ∀ {i k} [Fintype i] [Fintype k] (u : Matrix k i R) (X : M.Sub i) (Y : M.Sub k),
    δ (X.map u ⊔ Y) Y = δ X (Y.comap u)
  D4 : ∀ {i} [Fintype i] (X Y : M.Sub i), δ X Y = 0 → X ≤ Y
  D5up : ∀ {i} [Fintype i] (X : ℕ → M.Sub i), Monotone X →
    (⨆ n, δ (X n) (X 0)) < ∞ → ∃ Y, (∀ n, X n ≤ Y) ∧ Tendsto (fun n => δ Y (X n)) atTop (𝓝 0)
  D5down : ∀ {i} [Fintype i] (X : ℕ → M.Sub i), Antitone X →
    (⨆ n, δ (X 0) (X n)) < ∞ → ∃ Y, (∀ n, Y ≤ X n) ∧ Tendsto (fun n => δ (X n) Y) atTop (𝓝 0)

theorem indices {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{0} R) : Dimension M.toSubmoduleSystem M.rel where
  D1 X Y := ⟨fun h => M.rel_eq_zero_of_le h,M.rel_inf X Y⟩
  D2 _ _ _ := M.rel_add
  D3 := M.rel_map
  D4 _ _ := M.strict
  D5up X m b := by
    obtain ⟨Y,h,t⟩ := M.complete.up X m b.ne
    exact ⟨Y,fun n => M.strict (h n),t⟩
  D5down X m b := by
    obtain ⟨Y,h,t⟩ := M.complete.down X m b.ne
    exact ⟨Y,fun n => M.strict (h n),t⟩

abbrev scale (T : ClosedSubmoduleSystem) (s : ℝ) {i} [Fintype i] (X : T.Sub i) := T.scale s X

structure LocalLaws (T : ClosedSubmoduleSystem) : Prop where
  dimension : Dimension T.toSubmoduleSystem T.rel
  T1 : ∀ i [Fintype i], T.o.pow i ∈ T.L i ∧
    ∀ X ∈ T.L i, T.rel X (T.o.pow i) < ∞ ∧ T.rel (T.o.pow i) X < ∞
  T2 : ∀ {i k} [Fintype i] [Fintype k] [DecidableEq k] (u : Matrix k i ℤ) (v : Matrix i k ℤ),
    ∀ X ∈ T.L i, ∀ Y ∈ T.L k, X ⊓ Y.comap u ∈ T.L i ∧ X.map u ⊔ Y ∈ T.L k ∧
      X.directSum Y ∈ T.L (i ⊕ k) ∧ (u * v = 1 → X.map u ∈ T.L k ∧ X.comap v ∈ T.L k)
  T3 : ∀ {i} [Fintype i] (X : ℕ → T.Sub i) Y, (∀ n, X n ∈ T.L i) →
    Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0) → Y ∈ T.L i
  T4 : ∀ (s t : ℝ) i [Fintype i] (X Y : T.L i),
    T.shift (s+t) i X = T.shift s i (T.shift t i X) ∧
    T.rel (T.shift s i X).1 (T.shift s i Y).1 = T.rel X.1 Y.1 ∧
    (0 ≤ s → T.o.pow i ≤ scale T (-s) (T.o.pow i) ∧
      T.rel (scale T (-s) (T.o.pow i)) (T.o.pow i) = ENNReal.ofReal (s * Fintype.card i))
  T4ops : ∀ (s : ℝ) {i k} [Fintype i] [Fintype k] [DecidableEq k]
    (u : Matrix k i ℤ) (v : Matrix i k ℤ) (X : T.L i) (Y : T.L k),
    scale T s (X.1 ⊓ Y.1.comap u) = scale T s X.1 ⊓ (scale T s Y.1).comap u ∧
    scale T s (X.1.map u ⊔ Y.1) = (scale T s X.1).map u ⊔ scale T s Y.1 ∧
    scale T s (X.1.directSum Y.1) = (scale T s X.1).directSum (scale T s Y.1) ∧
    (u * v = 1 → scale T s (X.1.map u) = (scale T s X.1).map u ∧
      scale T s (X.1.comap v) = (scale T s X.1).comap v)
  T5 : ∀ {i k} [Fintype i] [Fintype k] (u : Matrix k i ℤ) (s : ℝ),
    ⊥ ∈ T.C i ∧ T.L i ≤ T.C i ∧ ∀ X ∈ T.C i, ∀ Y ∈ T.C k, X.map u ∈ T.C k ∧
      X ⊓ Y.comap u ∈ T.C i ∧ X.directSum Y ∈ T.C (i ⊕ k) ∧ scale T s X ∈ T.C i
  T6 : ∀ t i [Fintype i], (∀ X : T.L i, scale T t X.1 = (T.shift (-t) i X).1) ∧
    (0 ≤ t → ∀ X ∈ T.C i, scale T t X ≤ X)
  T7 : ∀ s t i [Fintype i], ∀ X ∈ T.C i,
    scale T s X ⊔ scale T t (T.o.pow i) = scale T s (X ⊔ scale T (t-s) (T.o.pow i)) ∧
    X ⊔ scale T t (T.o.pow i) ∈ T.L i
  T8 : ∀ i [Fintype i], ∀ X ∈ T.C i, ∀ Y ∈ T.C i,
    T.rel X Y = ⨆ n : ℕ, T.rel (X ⊔ Y ⊔ scale T n (T.o.pow i)) (Y ⊔ scale T n (T.o.pow i))
  T9 : ∀ {i} [Fintype i] (X : ℕ → T.Sub i), (∀ n, X n ∈ T.L i) →
    (∀ n, X n = T.subInProof n (X (n+1))) → ∃! Y, Y ∈ T.C i ∧ ∀ n : ℕ, T.subInProof n Y = X n
  T10 : ∀ i [Fintype i], ∀ X ∈ T.L i,
    Tendsto (fun s : ℝ => T.rel X (scale T (-s) (T.o.pow i)) + T.rel (scale T s (T.o.pow i)) X)
      atTop (𝓝 0)

theorem all_scales (T : ClosedSubmoduleSystem) : LocalLaws T where
  dimension := indices _
  T1 i _ := ⟨T.pow_mem i,fun X h => ⟨lt_top_iff_ne_top.mpr (T.fin X h).1,
    lt_top_iff_ne_top.mpr (T.fin X h).2⟩⟩
  T2 u v X h Y k := ⟨T.inf_comap_mem u X h Y k,T.map_sup_mem u X h Y k,T.directSum_mem X h Y k,
    fun e => ⟨(T.map_mem' u v e).1 X h,(T.map_mem' u v e).2 X h⟩⟩
  T3 := T.closed
  T4 s t i _ X Y := by
    refine ⟨T.shift_add s t i X,T.rel_shift_shift s i X Y,fun hs => ?_⟩
    unfold scale
    rw [T.scale_eq_shift_neg (-s) ⟨_,T.pow_mem i⟩,neg_neg]
    exact T.pow_le_shift_and_rel_eq s i hs
  T4ops := by
    intro s i k _ _ _ u v X Y
    unfold scale
    rw [T.scale_eq_shift_neg s X,T.scale_eq_shift_neg s Y,T.scale_eq_shift_neg s ⟨_,T.inf_comap_mem u X.1 X.2 Y.1 Y.2⟩,
      T.scale_eq_shift_neg s ⟨_,T.map_sup_mem u X.1 X.2 Y.1 Y.2⟩,T.scale_eq_shift_neg s ⟨_,T.directSum_mem X.1 X.2 Y.1 Y.2⟩]
    refine ⟨T.shift_inf_comap _ u X Y,T.shift_map_sup _ u X Y,T.shift_directSum _ X Y,fun h => ?_⟩
    rw [T.scale_eq_shift_neg s ⟨_,(T.map_mem' u v h).1 X.1 X.2⟩,T.scale_eq_shift_neg s ⟨_,(T.map_mem' u v h).2 X.1 X.2⟩]
    exact T.shift_map_and_comap _ u v h X
  T5 u s := ⟨T.bot_mem' _,T.L_le_C _,fun X h Y k => ⟨T.map_mem_C u X h,T.inf_comap_mem_C u X h Y k,
    T.directSum_mem_C X h Y k,T.scale_mem_C s X h⟩⟩
  T6 t i _ := ⟨T.scale_eq_shift_neg t,fun h => T.scale_le t h⟩
  T7 s t i _ X h := ⟨T.scale_sup_scale s t X h,T.sup_scale_mem_L t X h⟩
  T8 i _ := T.rel_eq_iSup_rel_sup_scale
  T9 X h e := by
    obtain ⟨Y,m,a⟩ := T.limit X h e
    exact ⟨Y,⟨m,a⟩,fun Z k => LocalCore.unique_limit k.1 m (fun n => (k.2 n).trans (a n).symm)⟩
  T10 i _ := T.tails

#print axioms indices
#print axioms all_scales
end AbsoluteShtuka.Realization.Spec
