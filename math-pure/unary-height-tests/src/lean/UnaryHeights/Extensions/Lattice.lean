module

public import UnaryHeights.Extensions.Closed

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Frame
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame T N)
  {i k : Type} [Fintype i] [Fintype k] {X Y : T.Sub i} {Z : T.Sub k}
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

theorem as_shift (s : ℝ) (x : T.L i) {y : f.L i} (e : f.j x.val = y.val) :
    (f.shift s i y).val = f.j (T.shift s i x).val := by
  rw [← show f.lat i x = y from Subtype.ext e]
  exact f.shift_j _ _

theorem in_c (x : T.L i) : x.val ∈ T.C i := T.L_le_C _ x.2

theorem add_map (t : Matrix k i ℤ) (x : T.L i) (y : T.L k) :
    f.j (x.val.map t ⊔ y.val) = (f.j x.val).map t ⊔ f.j y.val := by
  rw [f.add (T.map_mem_C _ _ (in_c x)) (in_c y),f.image _ (in_c x)]

theorem shift_eq (s : ℝ) (x : T.L i) : f.shift s i (f.lat i x) = f.lat i (T.shift s i x) :=
  Subtype.ext (f.shift_j s x)

def scaled : LatticeSystem.{0} ℤ where
  toCompleteMeasuredSubmoduleSystem := N
  o := f.j T.o
  L := f.L
  pow_mem i _ := ⟨_,T.pow_mem i,f.origin i⟩
  fin := by
    rintro i _ _ ⟨X,h,rfl⟩
    rw [← f.origin i,f.rel (T.L_le_C i h) h_ss_identity_mem,f.rel h_ss_identity_mem (T.L_le_C i h)]
    exact T.fin _ h
  inf_comap_mem := by
    rintro i k _ _ t _ ⟨X,h,rfl⟩ _ ⟨Y,g,rfl⟩
    exact ⟨_,T.inf_comap_mem t _ h _ g,f.pull _ (T.L_le_C _ h) (T.L_le_C _ g)⟩
  map_sup_mem := by
    rintro i k _ _ t _ ⟨X,h,rfl⟩ _ ⟨Y,g,rfl⟩
    exact ⟨_,T.map_sup_mem t _ h _ g,f.add_map t ⟨_,h⟩ ⟨_,g⟩⟩
  map_mem' := by
    intro i k _ _ _ t s e
    constructor
    · rintro _ ⟨X,h,rfl⟩
      exact ⟨_,(T.map_mem' t s e).1 _ h,f.image t (T.L_le_C _ h)⟩
    · rintro _ ⟨X,h,rfl⟩
      exact ⟨_,(T.map_mem' t s e).2 _ h,f.split t s e (T.L_le_C _ h)⟩
  directSum_mem := by
    rintro i k _ _ _ ⟨X,h,rfl⟩ _ ⟨Y,g,rfl⟩
    exact ⟨_,T.directSum_mem _ h _ g,f.direct (T.L_le_C _ h) (T.L_le_C _ g)⟩
  closed A B h d := (f.closed _).mem_of_tendsto (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr d)
    (Filter.Eventually.of_forall h)
  shift := f.shift
  shift_add := by
    intro s t i _ X
    obtain ⟨x,rfl⟩ := (f.lat i).surjective X
    rw [f.shift_eq,f.shift_eq,f.shift_eq,T.shift_add]
  rel_shift_shift := by
    intro s i _ X Y
    obtain ⟨x,rfl⟩ := (f.lat i).surjective X
    obtain ⟨y,rfl⟩ := (f.lat i).surjective Y
    rw [f.shift_j,f.shift_j,f.rel (in_c _) (in_c _),T.rel_shift_shift]
    exact (f.rel (in_c x) (in_c y)).symm
  pow_le_shift_and_rel_eq := by
    intro s i _ hs
    let x : T.L i := ⟨_,T.pow_mem i⟩
    rw [f.as_shift s x (f.origin i),← f.origin i,f.ord h_ss_identity_mem (in_c _),f.rel (in_c _) h_ss_identity_mem]
    exact T.pow_le_shift_and_rel_eq s i hs
  shift_map_sup := by
    intro s i k _ _ t X Y
    obtain ⟨x,rfl⟩ := (f.lat i).surjective X
    obtain ⟨y,rfl⟩ := (f.lat k).surjective Y
    rw [f.as_shift s ⟨_,T.map_sup_mem t _ x.2 _ y.2⟩ (f.add_map t x y),f.shift_j,f.shift_j,T.shift_map_sup]
    exact f.add_map t _ _
  shift_inf_comap := by
    intro s i k _ _ t X Y
    obtain ⟨x,rfl⟩ := (f.lat i).surjective X
    obtain ⟨y,rfl⟩ := (f.lat k).surjective Y
    rw [f.as_shift s ⟨_,T.inf_comap_mem t _ x.2 _ y.2⟩ (f.pull t (in_c x) (in_c y)),
      f.shift_j,f.shift_j,T.shift_inf_comap]
    exact f.pull t (in_c _) (in_c _)
  shift_map_and_comap := by
    intro r i k _ _ _ t s e X
    obtain ⟨x,rfl⟩ := (f.lat i).surjective X
    obtain ⟨a,b⟩ := T.shift_map_and_comap r t s e x
    constructor
    · rw [f.as_shift r ⟨_,(T.map_mem' t s e).1 _ x.2⟩ (f.image t (in_c x)),f.shift_j,a]
      exact f.image _ (in_c _)
    · rw [f.as_shift r ⟨_,(T.map_mem' t s e).2 _ x.2⟩ (f.split t s e (in_c x)),f.shift_j,b]
      exact f.split t s e (in_c _)
  shift_directSum := by
    intro r i k _ _ X Y
    obtain ⟨x,rfl⟩ := (f.lat i).surjective X
    obtain ⟨y,rfl⟩ := (f.lat k).surjective Y
    rw [f.as_shift r ⟨_,T.directSum_mem _ x.2 _ y.2⟩ (f.direct (in_c x) (in_c y)),
      f.shift_j,f.shift_j,T.shift_directSum]
    exact f.direct (in_c _) (in_c _)

end Frame
end LocalExtensions
