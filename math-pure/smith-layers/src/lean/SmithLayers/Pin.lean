module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Ext
public import Mathlib.Algebra.GroupWithZero.Action.Basic
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section
namespace SmithLayers

/-- A finite addition program. Reusing a parent, including doubling, is allowed. -/
structure Chain (n : ℕ) where
  a : Fin (n+1) → ℕ
  l : Fin n → Fin (n+1)
  r : Fin n → Fin (n+1)
  first : a 0 = 1
  left : ∀ i, l i < i.succ
  right : ∀ i, r i < i.succ
  add : ∀ i, a i.succ = a (l i) + a (r i)

variable {n : ℕ} {M : Type*} [AddCommGroup M]
section
variable {p : Chain n}
variable {Q : Type*} [AddCommGroup Q]
variable (A B C : AddSubgroup M)

/-- The universal pair, presented by the three elementary identifications. -/
def joint : AddSubgroup (M × M) where
  carrier := {z | ∃ b ∈ B, ∃ a ∈ A, ∃ c ∈ C, z = (b+c,a-c)}
  zero_mem' := ⟨0,B.zero_mem,0,A.zero_mem,0,C.zero_mem,by simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨b,hb,a,ha,c,hc,rfl⟩ ⟨d,hd,e,he,f,hf,rfl⟩
    exact ⟨b+d,B.add_mem hb hd,a+e,A.add_mem ha he,c+f,C.add_mem hc hf,
      by rw [Prod.mk_add_mk]; congr 1 <;> abel⟩
  neg_mem' := by
    rintro _ ⟨b,hb,a,ha,c,hc,rfl⟩
    exact ⟨-b,B.neg_mem hb,-a,A.neg_mem ha,-c,C.neg_mem hc,
      by apply Prod.ext <;> simp <;> abel⟩

abbrev PairQ := (M × M) ⧸ joint A B C
def firstMap : M →+ PairQ A B C :=
  (QuotientAddGroup.mk' (joint A B C)).comp (AddMonoidHom.inl M M)
def secondMap : M →+ PairQ A B C :=
  (QuotientAddGroup.mk' (joint A B C)).comp (AddMonoidHom.inr M M)

theorem first_kernel {t : M} (ha : t ∈ A) : firstMap A B C t = 0 ↔
    t ∈ (A ⊓ B) ⊔ (A ⊓ C) := by
  change ((↑(t, (0 : M))) : PairQ A B C) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨b,hb,a,ha',c,hc,he⟩
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    have ac := sub_eq_zero.mp h2.symm
    subst c
    have ba : b ∈ A := by
      rw [h1] at ha
      simpa using A.sub_mem ha ha'
    exact ⟨b,⟨ba,hb⟩,a,⟨ha',hc⟩,h1.symm⟩
  · rintro ⟨b,hb,c,hc,rfl⟩
    exact ⟨b,hb.2,c,hc.1,c,hc.2,by simp⟩

/-- Edge equations without the final pin. The joint quotient is one possible target. -/
structure Diagram (p : Chain n) (Q : Type*) [AddCommGroup Q] where
  x : Fin (n+1) → (M →+ Q)
  y : Fin (n+1) → (M →+ Q)
  w : Fin n → (M →+ Q)
  xb : ∀ i t, t ∈ B → x i t = 0
  ya : ∀ i t, t ∈ A → y i t = 0
  xy : ∀ i t, t ∈ C → x i t = y i t
  wa : ∀ i t, t ∈ A → w i t = x (p.l i) t
  wb : ∀ i t, t ∈ B → w i t = y (p.r i) t
  wc : ∀ i t, t ∈ C → w i t = x i.succ t

def witness (p : Chain n) : Diagram A B C p (PairQ A B C) := by
  have xb : ∀ b ∈ B, firstMap A B C b = 0 := by
    intro b hb
    exact (QuotientAddGroup.eq_zero_iff (N := joint A B C) (b,0)).mpr
      ⟨b,hb,0,A.zero_mem,0,C.zero_mem,by simp⟩
  have ya : ∀ a ∈ A, secondMap A B C a = 0 := by
    intro a ha
    exact (QuotientAddGroup.eq_zero_iff (N := joint A B C) (0,a)).mpr
      ⟨0,B.zero_mem,a,ha,0,C.zero_mem,by simp⟩
  have xy : ∀ c ∈ C, firstMap A B C c = secondMap A B C c := by
    intro c hc
    apply sub_eq_zero.mp
    change QuotientAddGroup.mk' (joint A B C) (c,0) -
      QuotientAddGroup.mk' (joint A B C) (0,c) = 0
    rw [← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨0,B.zero_mem,0,A.zero_mem,c,hc,by apply Prod.ext <;> simp⟩
  exact {
    x := fun i => p.a i • firstMap A B C
    y := fun i => p.a i • secondMap A B C
    w := fun i => p.a (p.l i) • firstMap A B C + p.a (p.r i) • secondMap A B C
    xb := by intro i t h; simp [xb t h]
    ya := by intro i t h; simp [ya t h]
    xy := by intro i t h; simp [xy t h]
    wa := by intro i t h; simp [ya t h]
    wb := by intro i t h; simp [xb t h]
    wc := by intro i t h; simp [xy t h, p.add, add_nsmul] }

variable {A B C}
theorem diagram_step (d : Diagram A B C p Q) {t : M}
    (ha : t ∈ A) (hbc : t ∈ B ⊔ C) (i : Fin n) :
    d.x i.succ t = d.x (p.l i) t + d.x (p.r i) t := by
  obtain ⟨b,hb,c,hc,rfl⟩ := AddSubgroup.mem_sup.mp hbc
  have h := d.wa i _ ha
  rw [map_add, d.wb i _ hb, d.wc i _ hc] at h
  have h' := d.ya (p.r i) _ ha
  rw [map_add, ← d.xy _ _ hc] at h'
  rw [← h, map_add, d.xb _ _ hb, map_add, d.xb _ _ hb]
  calc
    _ = d.x i.succ c + (d.y (p.r i) b + d.x (p.r i) c) := by rw [h']; abel
    _ = _ := by abel

theorem diagram_value (d : Diagram A B C p Q) {t : M}
    (ha : t ∈ A) (hbc : t ∈ B ⊔ C) (i : Fin (n+1)) :
    d.x i t = p.a i • d.x 0 t := by
  induction i using (measure (fun k : Fin (n+1) => k.val)).wf.induction with
  | h i ih =>
    cases i using Fin.cases with
    | zero => simp [p.first, one_nsmul]
    | succ j =>
      rw [diagram_step d ha hbc, ih _ (p.left j), ih _ (p.right j), p.add, add_nsmul]

theorem vanishes (d : Diagram A B C p Q) {t : M}
    (h : t ∈ (A ⊓ B) ⊔ (A ⊓ C)) (i : Fin (n+1)) : d.x i t = 0 := by
  obtain ⟨b,hb,c,hc,rfl⟩ := AddSubgroup.mem_sup.mp h
  rw [map_add, d.xb i b hb.2, d.xy i c hc.2, d.ya i c hc.1, add_zero]

/-- Testing just the canonical target already detects all forced endpoint relations. -/
theorem exact_pin (p : Chain n) {t : M} (ha : t ∈ A) (hbc : t ∈ B ⊔ C) :
    (∀ d : Diagram A B C p (PairQ A B C), d.x (Fin.last n) t = 0) ↔
    p.a (Fin.last n) • t ∈ (A ⊓ B) ⊔ (A ⊓ C) := by
  constructor
  · intro h
    apply (first_kernel A B C (A.nsmul_mem ha _)).mp
    rw [map_nsmul]
    simpa only [witness, AddMonoidHom.nsmul_apply] using h (witness A B C p)
  · intro h d
    rw [diagram_value d ha hbc, ← map_nsmul]
    exact vanishes d h 0


abbrev domain (A B C : AddSubgroup M) := A ⊓ (B ⊔ C)
abbrev old (A B C : AddSubgroup M) := ((A ⊓ B) ⊔ (A ⊓ C)).addSubgroupOf (domain A B C)
def pin (d : Diagram A B C p Q) (i : Fin (n+1)) : domain A B C →+ Q :=
  (d.x i).comp (domain A B C).subtype

theorem pin_multiple (d : Diagram A B C p Q) (i : Fin (n+1)) :
    pin d i = p.a i • pin d 0 := by
  ext t
  rw [AddMonoidHom.nsmul_apply]
  exact diagram_value d t.property.1 t.property.2 i

/-- For the unpinned presentation the witness factors through the presented group. -/
theorem initial_kernel (d : Diagram A B C p Q) (g : Q →+ PairQ A B C)
    (hg : (g.comp (d.x 0)) = firstMap A B C) : (pin d 0).ker = old A B C := by
  ext t
  change d.x 0 t.val = 0 ↔ t.val ∈ (A ⊓ B) ⊔ (A ⊓ C)
  constructor
  · intro h
    rw [← first_kernel A B C t.property.1, ← hg, AddMonoidHom.comp_apply, h, map_zero]
  · intro h
    exact vanishes d h 0

noncomputable def defectEquiv (d : Diagram A B C p Q) (g : Q →+ PairQ A B C)
    (hg : g.comp (d.x 0) = firstMap A B C) :
    (domain A B C ⧸ old A B C) ≃+ (pin d 0).range :=
  (QuotientAddGroup.quotientAddEquivOfEq (initial_kernel d g hg).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (pin d 0))

theorem witness_factor (p : Chain n) (A B C : AddSubgroup M) :
    (AddMonoidHom.id _).comp ((witness A B C p).x 0) = firstMap A B C := by
  ext t
  simp [witness, p.first, one_nsmul]

end
end SmithLayers
