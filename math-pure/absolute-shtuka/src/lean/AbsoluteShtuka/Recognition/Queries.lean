module

public import AbsoluteShtuka.Recognition.Close

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem AbsoluteShtuka.Realization
set_option maxHeartbeats 1800000
abbrev Rat (A : ArithmeticGaussianGeometry) := A.M.toCompleteMeasuredSubmoduleSystem
abbrev T (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := (A.pl p).T
abbrev Loc (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := (T A p).toCompleteMeasuredSubmoduleSystem
abbrev Res (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := (A.res p).M.toCompleteMeasuredSubmoduleSystem
variable {A B : ArithmeticGaussianGeometry} {i : Type} [Fintype i]

/-- The distinguished action on subspaces supplied by the vector witness. -/
def frobMark (ha : Verified A) (p : Nat.Primes) :=
  (ha.vector p).choose_spec.2.2.2.choose

/-- Closure rules only. No functionality, totality, or metric premise. -/
structure Sync (A B : ArithmeticGaussianGeometry) where
  r : Pair (Rat A) (Rat B)
  l : ∀ p, Pair (Loc A p) (Loc B p)
  s : ∀ p, Pair (Res A p) (Res B p)
  cut : ∀ x a, r.link ((A.F x).step a) ((B.F x).step a)
  move : ∀ g {i} [Fintype i] {x y}, r.link x y →
    r.link ((A.act.hom g).app i x) ((B.act.hom g).app i y)
  red : ∀ p {i} [Fintype i] {x : A.M.Sub i} {y}, r.link x y → (s p).link (A.red p x) (B.red p y)
  resCut : ∀ p x a, (s p).link (((A.res p).F x).step a) (((B.res p).F x).step a)
  resMove : ∀ p g {i} [Fintype i] {x y}, (s p).link x y →
    (s p).link (((A.res p).act.hom g).app i x) (((B.res p).act.hom g).app i y)
  frob : ∀ (ha : Verified A) (hb : Verified B) p {i} [Fintype i] {x y}, (s p).link x y →
    (s p).link (frobMark ha p i x) (frobMark hb p i y)
  sp : ∀ p {i} [Fintype i] {x : A.M.Sub i} {y}, r.link x y →
    (l p).link (A.realize p x) (B.realize p y)
  base : ∀ p i [Fintype i], (l p).link ((T A p).o.pow i) ((T B p).o.pow i)
  scale : ∀ p t {i} [Fintype i] {x y}, x ∈ (T A p).C i → y ∈ (T B p).C i →
    (l p).link x y → (l p).link ((T A p).scale t x) ((T B p).scale t y)
  action : ∀ p g {i} [Fintype i] {x y}, x ∈ (T A p).C i → y ∈ (T B p).C i →
    (l p).link x y → (l p).link ((A.localAct p).app g x) ((B.localAct p).app g y)
  glue : ∀ p {i} [Fintype i] {x y}, x ∈ (T A p).C i → y ∈ (T B p).C i →
    (∀ n : ℕ, (l p).link ((T A p).subInProof n x) ((T B p).subInProof n y)) → (l p).link x y
  weight : ∀ p (x : A.M.F) (y : B.M.F), (∀ t, r.link (x.step t) (y.step t)) →
    (l p).link ((A.pl p).realizeFiltration x).pt.val ((B.pl p).realizeFiltration y).pt.val

namespace Sync
variable (D : Sync A B)
def Matches : Prop := D.r.Unary ∧ (∀ p, (D.l p).Unary) ∧ ∀ p, (D.s p).Unary
def flip : Sync B A where
  r := D.r.flip
  l p := (D.l p).flip
  s p := (D.s p).flip
  cut := D.cut
  move := by intro g i _ x y a; exact D.move g a
  red := by intro p i _ x y a; exact D.red p a
  resCut := D.resCut
  resMove := by intro p g i _ x y a; exact D.resMove p g a
  frob := by intro b a p i _ x y u; exact D.frob a b p u
  sp := by intro p i _ x y a; exact D.sp p a
  base := D.base
  scale := by intro p t i _ x y a b c; exact D.scale p t b a c
  action := by intro p g i _ x y a b c; exact D.action p g b a c
  glue := by intro p i _ x y a b c; exact D.glue p b a c
  weight p x y a := D.weight p y x a

theorem reverse (h : D.Matches) : D.flip.Matches :=
  ⟨D.r.reverse h.1,fun p => (D.l p).reverse (h.2.1 p),fun p => (D.s p).reverse (h.2.2 p)⟩

theorem rational (ha : Verified A) (h : D.Matches) (i) [Fintype i] :
    D.r.dom i = Set.univ := by
  apply ha.minimal.1 D.r.dom D.r.linear (Pair.finite D.r h.1)
  rintro X ⟨x,a,_,rfl⟩
  exact ⟨_,D.cut x a⟩

theorem special (ha : Verified A) (h : D.Matches) (p : Nat.Primes) (i) [Fintype i] :
    (D.s p).dom i = Set.univ := by
  apply (ha.minimal.2 p).2 (D.s p).dom (D.s p).linear (Pair.finite (D.s p) (h.2.2 p))
  intro j _ x _
  obtain ⟨y,m⟩ := (show x ∈ D.r.dom j by rw [D.rational ha h]; trivial)
  exact ⟨_,D.red p m⟩
theorem tube (p : Nat.Primes) (t : ℝ) {x : (T A p).Sub i} {y} (u : (D.l p).link x y) :
    (D.l p).link ((T A p).subInProof t x) ((T B p).subInProof t y) :=
  (D.l p).join u (D.scale p t h_ss_identity_mem h_ss_identity_mem (D.base p i))
#print axioms reverse
#print axioms rational
#print axioms special
#print axioms tube
end Sync
end AbsoluteShtuka.Recognition
