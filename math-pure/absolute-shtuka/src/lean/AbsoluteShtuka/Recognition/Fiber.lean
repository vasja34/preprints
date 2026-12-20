module

public import AbsoluteShtuka.Recognition.Compare
public import AbsoluteShtuka.Profiles.Boundary

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem AbsoluteShtuka.Realization Sync
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] {M N U : Space R}
namespace Pair
variable (P : Pair M N) (Q : Pair N U)
def chain (h : P.Unary) : Pair M U where
  link x z := ∃ y, P.link x y ∧ Q.link y z
  zero i _ := ⟨_,P.zero i,Q.zero i⟩
  top i _ := ⟨_,P.top i,Q.top i⟩
  meet := by
    rintro i _ _ _ _ _ ⟨y,a,b⟩ ⟨v,c,d⟩
    exact ⟨_,P.meet a c,Q.meet b d⟩
  join := by
    rintro i _ _ _ _ _ ⟨y,a,b⟩ ⟨v,c,d⟩
    exact ⟨_,P.join a c,Q.join b d⟩
  map := by rintro i j _ _ t _ _ ⟨y,a,b⟩; exact ⟨_,P.map t a,Q.map t b⟩
  pre := by rintro i j _ _ t _ _ ⟨y,a,b⟩; exact ⟨_,P.pre t a,Q.pre t b⟩
  sum := by
    rintro i j _ _ _ _ _ _ ⟨y,a,b⟩ ⟨v,c,d⟩
    exact ⟨_,P.sum a c,Q.sum b d⟩
  lim := by
    intro i _ x z a b m l k
    choose y e d using m
    obtain ⟨u,f,g⟩ := P.lift h e l
    exact ⟨u,g,Q.lim d f k⟩
theorem passes (h : P.Unary) (k : Q.Unary) : (P.chain Q h).Unary := by
  rintro x y z w ⟨u,a,b⟩ ⟨v,c,d⟩ q q0
  exact (h a c q q0).trans (k b d q q0)
end Pair

variable {A B C : ArithmeticGaussianGeometry} (ha : Verified A) (hb : Verified B) (hc : Verified C)
section
variable (P : Sync A B) (Q : Sync B C) (h : P.Matches)
include ha h in
theorem middle (p : Nat.Primes) {i : Type} [Fintype i] {x : (T A p).Sub i} {y}
    (a : x ∈ (T A p).C i) (b : (P.l p).link x y) : y ∈ (T B p).C i := by
  rw [← (P.covers p ha h i).2] at a
  obtain ⟨_,z,c,e⟩ := a
  exact (P.l p).single (h.2.1 p) e b ▸ c

def combine (ha : Verified A) (hb : Verified B) : Sync A C where
  r := P.r.chain Q.r h.1
  l p := (P.l p).chain (Q.l p) (h.2.1 p)
  s p := (P.s p).chain (Q.s p) (h.2.2 p)
  cut x a := ⟨_,P.cut x a,Q.cut x a⟩
  move := by rintro g i _ _ _ ⟨y,a,b⟩; exact ⟨_,P.move g a,Q.move g b⟩
  red := by rintro p i _ _ _ ⟨y,a,b⟩; exact ⟨_,P.red p a,Q.red p b⟩
  resCut p x a := ⟨_,P.resCut p x a,Q.resCut p x a⟩
  resMove := by rintro p g i _ _ _ ⟨y,a,b⟩; exact ⟨_,P.resMove p g a,Q.resMove p g b⟩
  frob := by rintro m n p i _ _ _ ⟨y,a,b⟩; exact ⟨_,P.frob m hb p a,Q.frob hb n p b⟩
  sp := by rintro p i _ _ _ ⟨y,a,b⟩; exact ⟨_,P.sp p a,Q.sp p b⟩
  base p i _ := ⟨_,P.base p i,Q.base p i⟩
  scale := by
    rintro p t i _ x z a c ⟨y,e,d⟩
    have b := middle ha P h p a e
    exact ⟨_,P.scale p t a b e,Q.scale p t b c d⟩
  action := by
    rintro p g i _ x z a c ⟨y,e,d⟩
    have b := middle ha P h p a e
    exact ⟨_,P.action p g a b e,Q.action p g b c d⟩
  glue := by
    intro p i _ x z a c u
    obtain ⟨y,e⟩ := (P.l p).seek (P.entire p ha h) x
    refine ⟨y,e,Q.glue p (middle ha P h p a e) c fun n => ?_⟩
    obtain ⟨v,b,d⟩ := u n
    rw [← (P.l p).single (h.2.1 p) b (P.tube p n e)]
    exact d
  weight := by
    intro p x z m
    let f := P.r.arrow h.1 (P.rational ha h)
    have sz : SubAppCondition (M:=A.M) (N:=B.M) f := by
      intro i _ u
      have e := (P.r.complete h.1 (P.rational ha h) (P.flip.rational hb (P.reverse h))).2 u ⊥
      change A.M.rel u ⊥ = B.M.rel (f.app i u) (f.app i ⊥) at e
      rw [Hom.app_eq_bot] at e
      exact congrArg ENNReal.toReal e.symm
    let y := mapFiltration (M:=A.M) (N:=B.M) f (sz Unit) x
    have l : ∀ t, P.r.link (x.step t) (y.step t) := fun t => P.r.read (P.rational ha h) _
    refine ⟨_,P.weight p x y l,Q.weight p y z fun t => ?_⟩
    obtain ⟨v,e,d⟩ := m t
    rw [← P.r.single h.1 e (l t)]
    exact d
end

include ha hb in
theorem compose (u : Tests A B) (v : Tests B C) : Tests A C := by
  let P := least A B
  let Q := least B C
  have h : P.Matches := u
  have k : Q.Matches := v
  exact (combine P Q h ha hb).sufficient ⟨P.r.passes Q.r h.1 k.1,
    fun p => (P.l p).passes (Q.l p) (h.2.1 p) (k.2.1 p),
    fun p => (P.s p).passes (Q.s p) (h.2.2 p) (k.2.2 p)⟩

def Calibrated (A : ArithmeticGaussianGeometry) := Verified A ∧ Tests Ω A
theorem populated : Calibrated Ω := ⟨verified,reflexive _⟩
theorem categorical (a : Calibrated A) (b : Calibrated B) :
    ∃! f : Maps A B, IsIso f := (classification a.1 b.1).mp
      (compose a.1 verified (symmetric a.2) b.2)
theorem excludes :
    ¬ Tests AbsoluteShtuka.Profiles.left AbsoluteShtuka.Profiles.right := by
  intro h
  obtain ⟨a,b,_,_,e⟩ := AbsoluteShtuka.Profiles.counterexample
  obtain ⟨f,_,_⟩ := (classification a b).mp h
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact (e p).2.2.1.false (f.l p)
theorem proper : ∃ A, Verified A ∧ ¬ Calibrated A := by
  obtain ⟨a,b,m⟩ := AbsoluteShtuka.Profiles.against_original
  refine ⟨_,b,fun c => ?_⟩
  obtain ⟨f,k,_⟩ := categorical populated c
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact (m p).1 ⟨f.l p,((k.localFull p).1 Unit).1⟩
#print axioms Pair.passes
#print axioms combine
#print axioms compose
#print axioms populated
#print axioms categorical
#print axioms excludes
#print axioms proper
end AbsoluteShtuka.Recognition
