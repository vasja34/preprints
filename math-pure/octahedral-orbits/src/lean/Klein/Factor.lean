import Klein.Action

/-! A subgroup-product test. All quantifiers in the parameter test range
over elements of an abstract group, with one marked subgroup. -/
namespace Klein
open MulAction
universe u v
variable {G : Type u} [Group G]

def Inside (H : Subgroup G) (t g : G) := t⁻¹ * g * t ∈ H

/-- Intersection of the conjugates of H containing a and b.
The empty intersection is the entire group. -/
def hull (H : Subgroup G) (a b : G) : Subgroup G where
  carrier := {g | ∀ t, Inside H t a → Inside H t b → Inside H t g}
  one_mem' := by intro t _ _; simp [Inside]
  mul_mem' := by
    intro g f hg hf t ha hb
    have z := H.mul_mem (hg t ha hb) (hf t ha hb)
    simpa [Inside, mul_assoc] using z
  inv_mem' := by
    intro g hg t ha hb
    simpa [Inside, mul_assoc] using H.inv_mem (hg t ha hb)

def Factors (a : G) (U V : Subgroup G) := ∃ d ∈ U, d⁻¹ * a ∈ V

theorem factors_iff_product (a : G) (U V : Subgroup G) :
    Factors a U V ↔ ∃ d ∈ U, ∃ z ∈ V, a = d * z := by
  constructor
  · rintro ⟨d,hd,hz⟩
    exact ⟨d,hd,_,hz,(mul_inv_cancel_left d a).symm⟩
  · rintro ⟨d,hd,z,hz,rfl⟩
    exact ⟨d,hd,by rw [inv_mul_cancel_left]; exact hz⟩

def DoubleFactor (H : Subgroup G) : Prop :=
  ∀ a b : G, Factors a (hull H a a ⊓ hull H b b) (hull H (a⁻¹ * b) (a⁻¹ * b))

def TripleFactor (H : Subgroup G) : Prop :=
  ∀ a b c : G, Factors a (hull H a b ⊓ hull H a c ⊓ hull H b c)
    (hull H (a⁻¹ * b) (a⁻¹ * c))

/-- The purely algebraic parameter set. No action or tuple is used. -/
def Parameter (H : Subgroup G) : Prop :=
  IsCoatom H ∧ H.normalCore = ⊥ ∧ TripleFactor H ∧ ¬ DoubleFactor H

variable {X : Type v} [MulAction G X]

theorem inside_stab (p : X) (t a : G) :
    Inside (stabilizer G p) t a ↔ a • (t • p) = t • p := by
  rw [Inside,mem_stabilizer_iff,mul_smul,mul_smul,inv_smul_eq_iff]

theorem diff_fix (a b : G) (x : X) : (a⁻¹ * b) • x = x ↔ a • x = b • x := by
  rw [mul_smul,inv_smul_eq_iff,eq_comm]

variable [IsPretransitive G X]

theorem mem_hull (p : X) (a b d : G) :
    d ∈ hull (stabilizer G p) a b ↔
      ∀ x : X, a • x = x → b • x = x → d • x = x := by
  change (∀ t, Inside _ t a → Inside _ t b → Inside _ t d) ↔ _
  simp only [inside_stab]
  constructor
  · intro h x
    obtain ⟨t,rfl⟩ := exists_smul_eq G p x
    exact h t
  · exact fun h t => h (t • p)

theorem double_iff_pair (p : X) : DoubleFactor (stabilizer G p) ↔ PairRule G X := by
  unfold DoubleFactor Factors PairRule
  simp only [Subgroup.mem_inf, mem_hull, diff_fix]
  constructor
  · intro h a b
    obtain ⟨d,⟨u,v⟩,w⟩ := h a b
    exact ⟨d, fun x => ⟨fun t => t.elim (fun l => u x l l) (fun l => v x l l),
      fun t => w x t t⟩⟩
  · intro h a b
    obtain ⟨d,f⟩ := h a b
    exact ⟨d,⟨fun x l _ => (f x).1 (.inl l),fun x l _ => (f x).1 (.inr l)⟩,
      fun x t _ => (f x).2 t⟩

theorem triple_iff_rule (p : X) : TripleFactor (stabilizer G p) ↔ TripleRule G X := by
  unfold TripleFactor Factors TripleRule
  simp only [Subgroup.mem_inf, mem_hull, diff_fix]
  constructor
  · intro h a b c
    obtain ⟨d,⟨⟨u,v⟩,w⟩,z⟩ := h a b c
    exact ⟨d,fun x => ⟨fun t => t.elim (fun l => u x l.1 l.2)
      (fun s => s.elim (fun l => v x l.1 l.2) (fun l => w x l.1 l.2)),
      fun t => z x t.1 t.2⟩⟩
  · intro h a b c
    obtain ⟨d,f⟩ := h a b c
    exact ⟨d,⟨⟨fun x l m => (f x).1 (.inl ⟨l,m⟩),
      fun x l m => (f x).1 (.inr (.inl ⟨l,m⟩))⟩,
      fun x l m => (f x).1 (.inr (.inr ⟨l,m⟩))⟩,fun x t s => (f x).2 ⟨t,s⟩⟩

theorem core_iff_faithful (p : X) :
    (stabilizer G p).normalCore = ⊥ ↔ FaithfulSMul G X := by
  constructor
  · intro h
    constructor
    intro a b hab
    have v : a⁻¹ * b ∈ (stabilizer G p).normalCore := by
      intro t
      have q := (inside_stab p t⁻¹ (a⁻¹ * b)).mpr ((diff_fix _ _ _).mpr (hab _))
      simpa only [Inside, inv_inv] using q
    rw [h,Subgroup.mem_bot,inv_mul_eq_one] at v
    exact v
  · intro h
    apply bot_unique
    intro g hg
    rw [Subgroup.mem_bot]
    apply eq_of_smul_eq_smul (α := X)
    intro x
    obtain ⟨t,rfl⟩ := exists_smul_eq G p x
    rw [one_smul]
    apply (inside_stab p t g).mp
    simpa only [Inside, inv_inv] using hg t⁻¹

theorem primitive_test [Finite X] [Nontrivial X] (p : X) :
    Parameter (stabilizer G p) ↔
      IsPreprimitive G X ∧ FaithfulSMul G X ∧ ExactThree G X := by
  rw [Parameter, isCoatom_stabilizer_iff_preprimitive, core_iff_faithful,
    triple_iff_rule, double_iff_pair, exact_three_iff]

theorem coset_test [Finite G] (H : Subgroup G) :
    Parameter H ↔ Nontrivial (G ⧸ H) ∧ IsPreprimitive G (G ⧸ H) ∧
       FaithfulSMul G (G ⧸ H) ∧ ExactThree G (G ⧸ H) := by
  by_cases h : H = ⊤
  · exact iff_of_false (fun p => p.1.ne_top h) (fun p => (QuotientGroup.nontrivial_iff.mp p.1) h)
  · have nt : Nontrivial (G ⧸ H) := QuotientGroup.nontrivial_iff.mpr h
    rw [and_iff_right nt, ← primitive_test (G:=G) ((1 : G) : G ⧸ H), stabilizer_quotient]

end Klein
