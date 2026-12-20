module

public import AbsoluteShtuka.Profiles.Placed

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles.Window
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {p : Nat.Primes} (w : Window T p) {i j : Type} [Fintype i] [Fintype j]
set_option maxHeartbeats 1800000

theorem stays (s : ℝ) {X} (x : X ∈ w.latt i) : w.scale s X ∈ w.latt i := by
  obtain ⟨Y,y,rfl⟩ := x
  exact ⟨_,h_s_tendsto_mem s y,(w.at_scale s (lc y)).symm⟩

def shift (s : ℝ) (i : Type) [Fintype i] : w.latt i ≃o w.latt i where
  toFun X := ⟨_,w.stays (-s) X.2⟩
  invFun X := ⟨_,w.stays s X.2⟩
  left_inv := by
    rintro ⟨_,Y,y,rfl⟩
    apply Subtype.ext
    change w.scale s (w.scale (-s) (w.app Y)) = w.app Y
    rw [w.at_scale _ (lc y),w.at_scale _ (T.scale_mem_C _ _ (lc y)),
      ← ClosedSubmoduleSystem.single_eq_mul _ _ (lc y),add_neg_cancel,s_identity (lc y)]
  right_inv := by
    rintro ⟨_,Y,y,rfl⟩
    apply Subtype.ext
    change w.scale (-s) (w.scale s (w.app Y)) = w.app Y
    rw [w.at_scale _ (lc y),w.at_scale _ (T.scale_mem_C _ _ (lc y)),
      ← ClosedSubmoduleSystem.single_eq_mul _ _ (lc y),neg_add_cancel,s_identity (lc y)]
  map_rel_iff' := by
    rintro ⟨_,X,x,rfl⟩ ⟨_,Y,y,rfl⟩
    change w.scale (-s) (w.app X) ≤ w.scale (-s) (w.app Y) ↔ w.app X ≤ w.app Y
    rw [w.at_scale _ (lc x),w.at_scale _ (lc y),
      w.order (T.scale_mem_C _ _ (lc x)) (T.scale_mem_C _ _ (lc y)),w.order (lc x) (lc y),
      monotone_in_proof _ (lc x) (lc y)]

theorem shift_app (s : ℝ) {X : T.Sub i} (x : X ∈ T.L i) :
    w.scale (-s) (w.app X) = w.app (T.shift s i ⟨X,x⟩).val := by
  rw [w.at_scale _ (lc x), T.scale_eq_shift_neg _ ⟨X,x⟩,neg_neg]

theorem placed_inv (t : Matrix j i ℤ) : ∀ X ∈ w.latt i, ∀ Y ∈ w.latt j,
    X ⊓ Y.comap t ∈ w.latt i := by
  rintro _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
  exact ⟨_,T.inf_comap_mem t _ x _ y,w.pull t (lc x) (lc y)⟩

theorem placed_add (t : Matrix j i ℤ) : ∀ X ∈ w.latt i, ∀ Y ∈ w.latt j,
    X.map t ⊔ Y ∈ w.latt j := by
  rintro _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
  exact ⟨_,T.map_sup_mem t _ x _ y,by rw [w.join (T.map_mem_C _ _ (lc x)) (lc y),w.image _ (lc x)]⟩

theorem placed_split [DecidableEq j] (t : Matrix j i ℤ) (s : Matrix i j ℤ) (h : t*s = 1) :
    (∀ X ∈ w.latt i, X.map t ∈ w.latt j) ∧ ∀ X ∈ w.latt i, X.comap s ∈ w.latt j := by
  constructor
  · rintro _ ⟨X,x,rfl⟩
    exact ⟨_,(T.map_mem' t s h).1 _ x,w.image _ (lc x)⟩
  · rintro _ ⟨X,x,rfl⟩
    exact ⟨_,(T.map_mem' t s h).2 _ x,w.split h (lc x)⟩

theorem placed_sum : ∀ X ∈ w.latt i, ∀ Y ∈ w.latt j, X.directSum Y ∈ w.latt (i ⊕ j) := by
  rintro _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
  exact ⟨_,T.directSum_mem _ x _ y,w.direct (lc x) (lc y)⟩

def scaled : LatticeSystem.{0} ℤ where
  toCompleteMeasuredSubmoduleSystem := w.D
  o := w.app T.o
  L := w.latt
  pow_mem := w.basis
  fin := by
    rintro i _ _ ⟨X,x,rfl⟩
    rw [← w.unit,w.index (lc x) h_ss_identity_mem,w.index h_ss_identity_mem (lc x)]
    exact T.fin _ x
  inf_comap_mem := w.placed_inv
  map_sup_mem := w.placed_add
  map_mem' := w.placed_split
  directSum_mem := w.placed_sum
  closed := w.closed
  shift := w.shift
  shift_add := by
    rintro s t i _ ⟨_,X,x,rfl⟩
    apply Subtype.ext
    change w.scale (-(s+t)) (w.app X) = w.scale (-s) (w.scale (-t) (w.app X))
    rw [w.shift_app _ x,w.shift_app _ x,w.shift_app _ (T.shift t i ⟨X,x⟩).property,T.shift_add]
  rel_shift_shift := by
    rintro s i _ ⟨_,X,x,rfl⟩ ⟨_,Y,y,rfl⟩
    change w.D.rel (w.scale (-s) (w.app X)) (w.scale (-s) (w.app Y)) = w.D.rel (w.app X) (w.app Y)
    rw [w.at_scale _ (lc x),w.at_scale _ (lc y),w.index (T.scale_mem_C _ _ (lc x)) (T.scale_mem_C _ _ (lc y)),
      w.index (lc x) (lc y),rel_eq_enn_real _ (lc x) (lc y)]
  pow_le_shift_and_rel_eq := by
    intro s i _ h
    change (w.app T.o).pow i ≤ w.scale (-s) ((w.app T.o).pow i) ∧
      w.D.rel (w.scale (-s) ((w.app T.o).pow i)) ((w.app T.o).pow i) = _
    rw [← w.unit,w.shift_app s (T.pow_mem i),w.order h_ss_identity_mem (lc (T.shift s i ⟨_,T.pow_mem i⟩).2),
      w.index (lc (T.shift s i ⟨_,T.pow_mem i⟩).2) h_ss_identity_mem]
    exact T.pow_le_shift_and_rel_eq _ _ h
  shift_map_sup := by
    rintro s i j _ _ t ⟨_,X,x,rfl⟩ ⟨_,Y,y,rfl⟩
    change w.scale (-s) ((w.app X).map t ⊔ w.app Y) =
      (w.scale (-s) (w.app X)).map t ⊔ w.scale (-s) (w.app Y)
    rw [← w.image t (lc x),← w.join (T.map_mem_C _ _ (lc x)) (lc y),
      w.shift_app s (T.map_sup_mem t _ x _ y),T.shift_map_sup s t ⟨X,x⟩ ⟨Y,y⟩,w.shift_app _ x,w.shift_app _ y,
      w.join (T.map_mem_C _ _ (lc (T.shift s i ⟨X,x⟩).2)) (lc (T.shift s j ⟨Y,y⟩).2),
      w.image _ (lc (T.shift s i ⟨X,x⟩).2)]
  shift_inf_comap := by
    rintro s i j _ _ t ⟨_,X,x,rfl⟩ ⟨_,Y,y,rfl⟩
    change w.scale (-s) (w.app X ⊓ (w.app Y).comap t) =
      w.scale (-s) (w.app X) ⊓ (w.scale (-s) (w.app Y)).comap t
    rw [← w.pull _ (lc x) (lc y),w.shift_app _ (T.inf_comap_mem t _ x _ y),T.shift_inf_comap s t ⟨X,x⟩ ⟨Y,y⟩,
      w.shift_app _ x,w.shift_app _ y,w.pull _ (lc (T.shift s i ⟨X,x⟩).2) (lc (T.shift s j ⟨Y,y⟩).2)]
  shift_map_and_comap := by
    rintro r i j _ _ _ t s h ⟨_,X,x,rfl⟩
    change w.scale (-r) ((w.app X).map t) = (w.scale (-r) (w.app X)).map t ∧
      w.scale (-r) ((w.app X).comap s) = (w.scale (-r) (w.app X)).comap s
    rw [← w.image t (lc x),← w.split h (lc x),w.shift_app r ((T.map_mem' t s h).1 _ x),
      w.shift_app r ((T.map_mem' t s h).2 _ x),w.shift_app _ x,(T.shift_map_and_comap r t s h ⟨X,x⟩).1,
      (T.shift_map_and_comap r t s h ⟨X,x⟩).2,w.image _ (lc (T.shift r i ⟨X,x⟩).2),
      w.split h (lc (T.shift r i ⟨X,x⟩).2)]
    exact ⟨rfl,rfl⟩
  shift_directSum := by
    rintro s i j _ _ ⟨_,X,x,rfl⟩ ⟨_,Y,y,rfl⟩
    change w.scale (-s) ((w.app X).directSum (w.app Y)) =
      (w.scale (-s) (w.app X)).directSum (w.scale (-s) (w.app Y))
    rw [← w.direct (lc x) (lc y),w.shift_app _ (T.directSum_mem _ x _ y),T.shift_directSum s ⟨X,x⟩ ⟨Y,y⟩,
      w.shift_app _ x,w.shift_app _ y,w.direct (lc (T.shift s i ⟨X,x⟩).2) (lc (T.shift s j ⟨Y,y⟩).2)]

#print axioms shift
#print axioms scaled
end AbsoluteShtuka.Profiles.Window
