module

public import AbsoluteShtuka.Recognition.Record

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Realization Sync
set_option maxHeartbeats 2200000
variable {R : Type} [CommRing R] {M N : Space R}
namespace Pair
variable (P : Pair M N) (f : HomOf M N)
def Graph := ∀ {i} [Fintype i] (x : SubAt M i) y, P.link x y ↔ f.app i x = y
theorem sound (h : P.Graph f) (k : Full (M:=M) (N:=N) f) : P.Unary := by
  intro x y u v a b q _
  rw [← (h x u).mp a,← (h y v).mp b,k.2 x y]
theorem selected (h : P.Unary) (t : P.Total) : P.Graph (P.arrow h t) := by
  intro i _ x y
  exact ⟨fun e => P.single h (P.read t x) e,fun e => e ▸ P.read t x⟩
theorem from_least {D : Pair M N} {g : HomOf M N}
    (t : P.Total) (k : ∀ {i} [Fintype i] {x : SubAt M i} {y}, P.link x y → D.link x y)
    (e : D.Graph g) : P.Graph g := by
  intro i _ x y
  have m := (e x _).mp (k (P.read t x))
  refine ⟨fun a => (e x y).mp (k a),fun a => ?_⟩
  rw [← a,m]
  exact P.read t x
#print axioms sound
#print axioms selected
end Pair

structure Maps (A B : ArithmeticGaussianGeometry) where
  r : Pair.HomOf (Rat A) (Rat B)
  l : ∀ p, Pair.HomOf (Loc A p) (Loc B p)
  s : ∀ p, Pair.HomOf (Res A p) (Res B p)

variable {A B : ArithmeticGaussianGeometry}
def Represents (D : Sync A B) (f : Maps A B) :=
  D.r.Graph f.r ∧ (∀ p, (D.l p).Graph (f.l p)) ∧ ∀ p, (D.s p).Graph (f.s p)
structure IsIso (f : Maps A B) : Prop where
  rational : Pair.Full (M:=Rat A) (N:=Rat B) f.r
  localFull : ∀ p, Pair.Full (M:=Loc A p) (N:=Loc B p) (f.l p)
  special : ∀ p, Pair.Full (M:=Res A p) (N:=Res B p) (f.s p)
  rules : ∃ D : Sync A B, Represents D f
  tags : ∀ p i [Fintype i] (x : (T A p).Sub i),
    (x ∈ (T A p).L i ↔ (f.l p).app i x ∈ (T B p).L i) ∧
    (x ∈ (T A p).C i ↔ (f.l p).app i x ∈ (T B p).C i)

theorem IsIso.tests {f : Maps A B} (k : IsIso f) : Tests A B := by
  obtain ⟨D,r,l,s⟩ := k.rules
  exact D.sufficient ⟨D.r.sound f.r r k.rational,
    fun p => (D.l p).sound _ (l p) (k.localFull p),
    fun p => (D.s p).sound _ (s p) (k.special p)⟩

theorem IsIso.graph (ha : Verified A) {f : Maps A B} (k : IsIso f) : Represents (least A B) f := by
  obtain ⟨D,r,l,s⟩ := k.rules
  let E := least A B
  exact ⟨E.r.from_least (E.rational ha k.tests) (fun a => a D) r,
    fun p => (E.l p).from_least (E.entire p ha k.tests) (fun a => a D) (l p),
    fun p => (E.s p).from_least (E.special ha k.tests p) (fun a => a D) (s p)⟩

theorem IsIso.unique (ha : Verified A) {f g : Maps A B} (a : IsIso f) (b : IsIso g) : f = g := by
  let E := least A B
  obtain ⟨r,l,s⟩ := a.graph ha
  obtain ⟨u,v,w⟩ := b.graph ha
  have er := E.r.unique (E.rational ha a.tests) (f:=f.r) (g:=g.r)
    (fun q => (r _ _).mp q) (fun q => (u _ _).mp q)
  have el : f.l = g.l := funext fun p => (E.l p).unique (E.entire p ha a.tests)
    (fun q => (l p _ _).mp q) (fun q => (v p _ _).mp q)
  have es : f.s = g.s := funext fun p => (E.s p).unique (E.special ha a.tests p)
    (fun q => (s p _ _).mp q) (fun q => (w p _ _).mp q)
  cases f; cases g; congr

theorem restore (D : Sync A B) (ha : Verified A) (hb : Verified B) (h : D.Matches) :
    ∃ f : Maps A B, IsIso f := by
  let f : Maps A B := ⟨D.r.arrow h.1 (D.rational ha h),
    fun p => (D.l p).arrow (h.2.1 p) (D.entire p ha h),
    fun p => (D.s p).arrow (h.2.2 p) (D.special ha h p)⟩
  have rev := D.reverse h
  have G : Represents D f :=
    ⟨D.r.selected h.1 (D.rational ha h),
      fun p => (D.l p).selected (h.2.1 p) (D.entire p ha h),fun p => (D.s p).selected (h.2.2 p) (D.special ha h p)⟩
  refine ⟨f, D.r.complete h.1 (D.rational ha h) (D.flip.rational hb rev),
    fun p => (D.l p).complete (h.2.1 p) (D.entire p ha h) (D.flip.entire p hb rev),
    fun p => (D.s p).complete (h.2.2 p) (D.special ha h p) (D.flip.special hb rev p),⟨D,G⟩,?_⟩
  intro p i _ x
  let y := (f.l p).app i x
  have m : (D.l p).link x y := (G.2.1 p _ _).mpr rfl
  obtain ⟨la,ca⟩ := D.covers p ha h i
  obtain ⟨lb,cb⟩ := D.flip.covers p hb rev i
  constructor
  · change x ∈ (T A p).L i ↔ y ∈ (T B p).L i
    constructor
    · intro a
      rw [← la] at a
      obtain ⟨_,z,c,b⟩ := a
      exact (D.l p).single (h.2.1 p) b m ▸ c
    · intro a
      rw [← lb] at a
      obtain ⟨_,z,c,b⟩ := a
      exact (D.flip.l p).single (rev.2.1 p) b m ▸ c
  · change x ∈ (T A p).C i ↔ y ∈ (T B p).C i
    constructor
    · intro a
      rw [← ca] at a
      obtain ⟨_,z,c,b⟩ := a
      exact (D.l p).single (h.2.1 p) b m ▸ c
    · intro a
      rw [← cb] at a
      obtain ⟨_,z,c,b⟩ := a
      exact (D.flip.l p).single (rev.2.1 p) b m ▸ c

theorem classification (ha : Verified A) (hb : Verified B) :
    Tests A B ↔ ∃! f : Maps A B, IsIso f := by
  constructor
  · intro h
    obtain ⟨f,m⟩ := restore (least A B) ha hb h
    exact ⟨f,m,fun _ g => g.unique ha m⟩
  · rintro ⟨_,m,_⟩;exact m.tests
#print axioms IsIso.tests
#print axioms IsIso.graph
#print axioms IsIso.unique
#print axioms restore
#print axioms classification
end AbsoluteShtuka.Recognition
