module

public import SmithLayers.Mixed

@[expose] public section
namespace SmithLayers
namespace Split
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- J is the inclusion of A in A × C. The three marks here already
include the common ambient floor. K has a marked integral retraction. -/
theorem eliminate (P : AddSubgroup A) (R : AddSubgroup B) (T H : AddSubgroup C)
    (K : B →+ A × C) (L : A × C →+ B)
    (sectionK : Function.LeftInverse L K)
    (forward : R.map K ≤ P.prod T)
    (back : (P.prod T).map L ≤ R)
    (sub : H ≤ T) :
    (P.prod H).comap K = R ⊓ H.comap ((AddMonoidHom.snd A C).comp K) := by
  ext y
  change ((K y).1 ∈ P ∧ (K y).2 ∈ H) ↔ y ∈ R ∧ (K y).2 ∈ H
  constructor
  · rintro ⟨u,v⟩
    exact ⟨back ⟨K y,⟨u,sub v⟩,sectionK y⟩,v⟩
  · rintro ⟨h,v⟩
    exact ⟨(forward (show K y ∈ R.map K from ⟨y,h,rfl⟩)).1,v⟩

/-- Only the lower projection is changed. No mixing of the two
source marks is permitted in this reduction. -/
theorem change (G D : B →+ C) (V : B ≃+ B) (U : C ≃+ C)
    (R : AddSubgroup B) (H : AddSubgroup C)
    (smith : ∀ y, U (G (V y)) = D y)
    (source : ∀ y, V y ∈ R ↔ y ∈ R)
    (floor : ∀ z, U z ∈ H ↔ z ∈ H) :
    (R ⊓ H.comap G).comap V.toAddMonoidHom = R ⊓ H.comap D := by
  ext y
  change (V y ∈ R ∧ G (V y) ∈ H) ↔ (y ∈ R ∧ D y ∈ H)
  rw [source,← floor (G (V y)),smith]

/-- A diagonal test is one scalar condition per source position.
A zero scalar leaves just the mark condition. -/
theorem diagonal {J : Type*} (P H : AddSubgroup B) (q : J → ℕ) (y : J → B) :
    ((∀ i, y i ∈ P) ∧ (∀ i, q i • y i ∈ H)) ↔
    ∀ i, y i ∈ P ∧ (q i ≠ 0 → q i • y i ∈ H) := by
  constructor
  · exact fun s i => ⟨s.1 i,fun _ => s.2 i⟩
  · refine fun s => ⟨fun i => (s i).1,fun i => ?_⟩
    by_cases a : q i = 0
    · simp [a]
    · exact (s i).2 a

end Split
end SmithLayers
