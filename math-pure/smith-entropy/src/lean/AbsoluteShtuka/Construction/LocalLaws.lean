module

public import AbsoluteShtuka.Construction.EntropyLaw

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Laws
open ArithmeticProofFramework Filter Topology
open scoped ENNReal

structure Dimension {R : Type} [CommRing R] (D : CompleteMeasuredSubmoduleSystem.{0} R) : Prop where
  zero : ∀ {ι} [Fintype ι] {X Y : D.Sub ι}, D.rel X Y = 0 ↔ X ≤ Y
  meet : ∀ {ι} [Fintype ι] (X Y : D.Sub ι), D.rel X (X ⊓ Y) = D.rel X Y
  chain : ∀ {ι} [Fintype ι] {X Y Z : D.Sub ι}, Z ≤ Y → Y ≤ X →
    D.rel X Z = D.rel X Y + D.rel Y Z
  image : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι R) (X : D.Sub ι) (Y : D.Sub κ),
    D.rel (X.map u ⊔ Y) Y = D.rel X (Y.comap u)
  up : ∀ {ι} [Fintype ι] (X : ℕ → D.Sub ι), Monotone X → (⨆ n, D.rel (X n) (X 0)) ≠ ∞ →
    ∃ Y, (∀ n, X n ≤ Y) ∧ Tendsto (fun n => D.rel Y (X n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (X : ℕ → D.Sub ι), Antitone X → (⨆ n, D.rel (X 0) (X n)) ≠ ∞ →
    ∃ Y, (∀ n, Y ≤ X n) ∧ Tendsto (fun n => D.rel (X n) Y) atTop (𝓝 0)

theorem dimension {R : Type} [CommRing R] (D : CompleteMeasuredSubmoduleSystem.{0} R) : Dimension D where
  zero := ⟨D.strict,D.rel_eq_zero_of_le⟩
  meet := D.rel_inf
  chain := D.rel_add
  image := D.rel_map
  up := by
    intro ι _ X h k
    obtain ⟨Y,d,f⟩ := D.complete.up X h k
    exact ⟨Y,fun n => D.strict (d n),f⟩
  down := by
    intro ι _ X h k
    obtain ⟨Y,d,f⟩ := D.complete.down X h k
    exact ⟨Y,fun n => D.strict (d n),f⟩

structure Scaled (T : ClosedSubmoduleSystem) : Prop where
  dimension : Dimension T.toCompleteMeasuredSubmoduleSystem
  included : ∀ ι [Fintype ι], T.L ι ≤ T.C ι
  origin : ∀ ι [Fintype ι], T.o.pow ι ∈ T.L ι
  finite : ∀ {ι} [Fintype ι], ∀ X ∈ T.L ι, T.rel X (T.o.pow ι) ≠ ∞ ∧ T.rel (T.o.pow ι) X ≠ ∞
  intersect : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ), ∀ X ∈ T.L ι,
    ∀ Y ∈ T.L κ, X ⊓ Y.comap u ∈ T.L ι
  sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ), ∀ X ∈ T.L ι,
    ∀ Y ∈ T.L κ, X.map u ⊔ Y ∈ T.L κ
  retract : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (u : Matrix κ ι ℤ)
    (v : Matrix ι κ ℤ), u * v = 1 → ∀ X ∈ T.L ι, X.map u ∈ T.L κ ∧ X.comap v ∈ T.L κ
  direct : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ X ∈ T.L ι, ∀ Y ∈ T.L κ,
    X.directSum Y ∈ T.L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (X : ℕ → T.Sub ι) Y, (∀ n, X n ∈ T.L ι) →
    Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0) → Y ∈ T.L ι
  add : ∀ s t ι [Fintype ι] X, T.shift (s+t) ι X = T.shift s ι (T.shift t ι X)
  preserve : ∀ s ι [Fintype ι] (X Y : T.L ι), T.rel (T.shift s ι X).1 (T.shift s ι Y).1 = T.rel X.1 Y.1
  norm : ∀ s ι [Fintype ι], 0 ≤ s →
    T.o.pow ι ≤ (T.shift s ι ⟨_,T.pow_mem ι⟩).1 ∧
    T.rel (T.shift s ι ⟨_,T.pow_mem ι⟩).1 (T.o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shiftSum : ∀ s {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ) (X : T.L ι) (Y : T.L κ),
    (T.shift s κ ⟨_,T.map_sup_mem u X.1 X.2 Y.1 Y.2⟩).1 = (T.shift s ι X).1.map u ⊔ (T.shift s κ Y).1
  shiftMeet : ∀ s {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ) (X : T.L ι) (Y : T.L κ),
    (T.shift s ι ⟨_,T.inf_comap_mem u X.1 X.2 Y.1 Y.2⟩).1 = (T.shift s ι X).1 ⊓ (T.shift s κ Y).1.comap u
  shiftRetract : ∀ s {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (u : Matrix κ ι ℤ)
    (v : Matrix ι κ ℤ) (h : u * v = 1) (X : T.L ι),
    (T.shift s κ ⟨_,(T.map_mem' u v h).1 X.1 X.2⟩).1 = (T.shift s ι X).1.map u ∧
    (T.shift s κ ⟨_,(T.map_mem' u v h).2 X.1 X.2⟩).1 = (T.shift s ι X).1.comap v
  shiftPair : ∀ s {ι κ} [Fintype ι] [Fintype κ] (X : T.L ι) (Y : T.L κ),
    (T.shift s (ι ⊕ κ) ⟨_,T.directSum_mem X.1 X.2 Y.1 Y.2⟩).1 = (T.shift s ι X).1.directSum (T.shift s κ Y).1
  zero : ∀ ι [Fintype ι], ⊥ ∈ T.C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ), ∀ X ∈ T.C ι, X.map u ∈ T.C κ
  pre : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ), ∀ X ∈ T.C ι, ∀ Y ∈ T.C κ,
    X ⊓ Y.comap u ∈ T.C ι
  pair : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ X ∈ T.C ι, ∀ Y ∈ T.C κ, X.directSum Y ∈ T.C (ι ⊕ κ)
  scale : ∀ t {ι} [Fintype ι], ∀ X ∈ T.C ι, T.scale t X ∈ T.C ι
  inverse : ∀ t {ι} [Fintype ι] (X : T.L ι), T.scale t X.1 = (T.shift (-t) ι X).1
  contract : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ X ∈ T.C ι, T.scale t X ≤ X
  translate : ∀ t r {ι} [Fintype ι], ∀ X ∈ T.C ι, T.scale t X ⊔ T.scale r (T.o.pow ι) =
    T.scale t (X ⊔ T.scale (r-t) (T.o.pow ι))
  enlarge : ∀ r {ι} [Fintype ι], ∀ X ∈ T.C ι, X ⊔ T.scale r (T.o.pow ι) ∈ T.L ι
  truncate : ∀ {ι} [Fintype ι], ∀ X ∈ T.C ι, ∀ Y ∈ T.C ι, T.rel X Y =
    ⨆ n : ℕ, T.rel (X ⊔ Y ⊔ T.scale n (T.o.pow ι)) (Y ⊔ T.scale n (T.o.pow ι))
  limit : ∀ {ι} [Fintype ι] (X : ℕ → T.Sub ι), (∀ n, X n ∈ T.L ι) →
    (∀ n, X n = X (n+1) ⊔ T.scale n (T.o.pow ι)) →
    ∃ Y ∈ T.C ι, ∀ n : ℕ, Y ⊔ T.scale n (T.o.pow ι) = X n
  tails : ∀ {ι} [Fintype ι], ∀ X ∈ T.L ι, Tendsto (fun r : ℝ =>
    T.rel X (T.scale (-r) (T.o.pow ι)) + T.rel (T.scale r (T.o.pow ι)) X) atTop (𝓝 0)

theorem scaled (T : ClosedSubmoduleSystem) : Scaled T where
  dimension := dimension _
  included := T.L_le_C
  origin := T.pow_mem
  finite := T.fin
  intersect := T.inf_comap_mem
  sum := T.map_sup_mem
  retract := by
    intro ι κ _ _ _ u v h X mem
    exact ⟨(T.map_mem' u v h).1 X mem,(T.map_mem' u v h).2 X mem⟩
  direct := T.directSum_mem
  closed := T.closed
  add := T.shift_add
  preserve := T.rel_shift_shift
  norm := T.pow_le_shift_and_rel_eq
  shiftSum := T.shift_map_sup
  shiftMeet := T.shift_inf_comap
  shiftRetract := T.shift_map_and_comap
  shiftPair := T.shift_directSum
  zero := T.bot_mem'
  map := T.map_mem_C
  pre := T.inf_comap_mem_C
  pair := T.directSum_mem_C
  scale := T.scale_mem_C
  inverse := T.scale_eq_shift_neg
  contract := T.scale_le
  translate := T.scale_sup_scale
  enlarge := T.sup_scale_mem_L
  truncate := T.rel_eq_iSup_rel_sup_scale
  limit := T.limit
  tails := T.tails

#print axioms dimension
#print axioms scaled
end AbsoluteShtuka.Laws
