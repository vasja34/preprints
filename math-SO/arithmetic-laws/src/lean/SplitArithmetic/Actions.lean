import SplitArithmetic.Levels
import SplitArithmetic.Operators

/-! The action identity is initially required on nonempty inputs only.
One *single* substitution must work on every such bag. -/
namespace SplitArithmetic
open Matrix
variable {ι : Type} [Fintype ι]

def Strict (P : ArrayZ ι) (q : Label ι) (f : Plane → Plane) :=
  ∃ M : ArrayZ ι, Legal M ∧ (∀ x, Bag x → M *ᵥ (P *ᵥ x) = P *ᵥ (M *ᵥ x)) ∧
    ∀ z, Bag z → q (M *ᵥ z) = f (q z)

def correction (q : Label ι) (x y : Col ι) (k : ℤ) : Col ι →ₗ[ℤ] Col ι :=
  k • LinearMap.id + (LinearMap.fst ℤ ℤ ℤ ∘ₗ q).smulRight x +
    (LinearMap.snd ℤ ℤ ℤ ∘ₗ q).smulRight y

omit [Fintype ι] in
theorem correction_at (q : Label ι) (x y : Col ι) (k : ℤ) (z : Col ι) :
    correction q x y k z = k • z + (q z).1 • x + (q z).2 • y := rfl

variable {P : ArrayZ ι} {q : Label ι} {m : ℤ} {f : Plane → Plane}

omit [Fintype ι] in
theorem marked_map (T : Op) (k : ℤ)
    (x y : Col ι) (hx : q x = (T.a-k,T.c)) (hy : q y = (T.b,T.d-k))
    (z : Col ι) : q (correction q x y k z) = act T (q z) := by
  rw [correction_at, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hx, hy]
  ext <;> simp [act] <;> ring

variable [DecidableEq ι]

theorem commuting_map (c : Chart P q) (k : ℤ) {x y : Col ι}
    (hx : P *ᵥ x = x) (hy : P *ᵥ y = y) :
    let M := LinearMap.toMatrix' (correction q x y k)
    M * P = P * M := by
  dsimp only
  apply commutes_at_once.mp
  intro z _
  simp only [LinearMap.toMatrix'_mulVec, correction_at, c.respects, mulVec_add,
    mulVec_smul, hx, hy]

variable [Nonempty ι]

theorem Strict.additive (s : Sheet P) (c : Chart P q) (h : Strict P q f) :
    ∀ x y, f (x+y) = f x + f y := by
  obtain ⟨M, _, _, g⟩ := h
  intro x y
  obtain ⟨a, ha, rfl⟩ := c.represent s x
  obtain ⟨b, hb, rfl⟩ := c.represent s y
  rw [← g a ha, ← g b hb, ← map_add, ← g (a+b) (bag_more ha hb.1), mulVec_add, map_add]

theorem extends_signed (s : Sheet P) (c : Chart P q) (h : Strict P q f) :
    ∃ M : ArrayZ ι, Legal M ∧ M * P = P * M ∧ ∀ z, q (M *ᵥ z) = f (q z) := by
  obtain ⟨T, rfl, _⟩ := additive_matrix f (h.additive s c)
  obtain ⟨M, g, r, u⟩ := h
  refine ⟨M, g, commutes_at_once.mp r, ?_⟩
  intro z
  obtain ⟨x, y, hx, hy, rfl⟩ := parts z
  rw [mulVec_sub, map_sub, u _ hx, u _ hy, map_sub, sub_eq_add_neg, sub_eq_add_neg,
      act_add, ← neg_one_zsmul (q y), act_scale, neg_one_zsmul]

theorem preserves_mark (s : Sheet P) (c : Chart P q) (h : Strict P q f)
    (a : Plane) (u : mark P q a) : mark P q (f a) := by
  obtain ⟨M, _, e, v⟩ := extends_signed s c h
  obtain ⟨z, t, rfl⟩ := u
  exact ⟨M *ᵥ z, by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, t], v z⟩

theorem strict_lift (s : Sheet P) (d : Frame P q m) {T : Op} (h : permitted m T) :
    ∃ M : ArrayZ ι, (∀ i j, 0 < M i j) ∧ M * P = P * M ∧
      ∀ z, q (M *ᵥ z) = act T (q z) := by
  obtain ⟨x, hx, vx⟩ := (d.stationary (T.a-T.d,T.c)).mpr h
  obtain ⟨y, hy, vy⟩ := (d.stationary (T.b,T.d-T.d)).mpr (by simp [level])
  have hp := commuting_map d.toChart T.d hx hy
  obtain ⟨M, a, b, g⟩ := repair s q.toAddMonoidHom d.respects hp
  refine ⟨M, a, b, fun z => (g z).trans ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact marked_map T T.d x y vx vy z

theorem action_test (s : Sheet P) (d : Frame P q m) (T : Op) :
    Strict P q (act T) ↔ permitted m T := by
  constructor
  · intro h
    exact (act_on_line T m).mp fun a g =>
      (d.stationary _).mp (preserves_mark s d.toChart h a ((d.stationary _).mpr g))
  intro h
  obtain ⟨M, a, b, g⟩ := strict_lift s d h
  exact ⟨M, positive_legal a, commutes_at_once.mpr b, fun z _ => g z⟩

theorem full_supply (s : Sheet P) (d : Frame P q m) :
    Strict P q f ↔ ∃! T : Op, f = act T ∧ permitted m T := by
  constructor
  · intro h
    obtain ⟨T, e, u⟩ := additive_matrix f (h.additive s d.toChart)
    exact ⟨T, ⟨e, (action_test s d T).mp (e ▸ h)⟩, fun A g => u A g.1⟩
  rintro ⟨T, ⟨rfl,b⟩, _⟩
  exact (action_test s d T).mpr b

end SplitArithmetic
