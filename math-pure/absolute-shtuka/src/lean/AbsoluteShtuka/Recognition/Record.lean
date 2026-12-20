module

public import AbsoluteShtuka.Recognition.Local

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem Filter Topology AbsoluteShtuka.Realization
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1900000
variable {A B : ArithmeticGaussianGeometry} {R : Type} [CommRing R] {M N : Space R}

namespace Pair
def common {ι : Type 1} (F : ι → Pair M N) : Pair M N where
  link x y := ∀ k, (F k).link x y
  zero i _ k := (F k).zero i
  top i _ k := (F k).top i
  meet a b k := (F k).meet (a k) (b k)
  join a b k := (F k).join (a k) (b k)
  map := by intro i j _ _ t x y h k;exact (F k).map t (h k)
  pre := by intro i j _ _ t x y h k;exact (F k).pre t (h k)
  sum a b k := (F k).sum (a k) (b k)
  lim h a b k := (F k).lim (fun n => h n k) a b
def diagonal (M : Space R) : Pair M M where
  link x y := x = y
  zero _ _ := rfl
  top _ _ := rfl
  meet := by intros;congr
  join := by intros;congr
  map := by intros;congr
  pre := by intros;congr
  sum := by intros;congr
  lim := by
    intro i _ x y a b e l k
    have : x = y := funext e
    subst y
    exact tendsto_nhds_unique (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr l) (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr k)
theorem diag (M : Space R) : (diagonal M).Unary := by
  rintro x y _ _ rfl rfl _ _
  exact Iff.rfl

def Total (P : Pair M N) := ∀ i [Fintype i], P.dom i = Set.univ
variable (P : Pair M N)
theorem seek (t : P.Total) {i : Type} [Fintype i] (x : SubAt M i) : ∃ y, P.link x y :=
  show x ∈ P.dom i by rw [t i];trivial
def pick (t : P.Total) {i : Type} [Fintype i] (x : SubAt M i) := (P.seek t x).choose
theorem read (t : P.Total) {i : Type} [Fintype i] (x : SubAt M i) :
    P.link x (P.pick t x) := (P.seek t x).choose_spec

def arrow (h : P.Unary) (t : P.Total) : M.toSubmoduleSystem.Hom N.toSubmoduleSystem where
  app i _ := {
    toFun := P.pick t
    map_sup' := fun x y => P.single h (P.read t _) (P.join (P.read t x) (P.read t y))
    map_inf' := fun x y => P.single h (P.read t _) (P.meet (P.read t x) (P.read t y))
    map_top' := P.single h (P.read t _) (P.top i)
    map_bot' := P.single h (P.read t _) (P.zero i) }
  app_map u x := P.single h (P.read t _) (P.map u (P.read t x))
  app_comap u x := P.single h (P.read t _) (P.pre u (P.read t x))

abbrev HomOf (M N : Space R) := M.toSubmoduleSystem.Hom N.toSubmoduleSystem
def Full (f : HomOf M N) := (∀ i [Fintype i], Function.Bijective (f.app i)) ∧
  (∀ {i} [Fintype i] (x y : SubAt M i), M.rel x y = N.rel (f.app i x) (f.app i y))
theorem complete (h : P.Unary) (t : P.Total) (s : P.flip.Total) :
    Full (M:=M) (N:=N) (P.arrow h t) := by
  refine ⟨fun i _ => ⟨?_,?_⟩,fun x y => P.index h (P.read t x) (P.read t y)⟩
  · intro x y e
    change P.pick t x = P.pick t y at e
    exact P.flip.single (P.reverse h) (P.read t x)
      (show P.link y (P.pick t x) from e.symm ▸ P.read t y)
  · intro y
    obtain ⟨x,a⟩ := P.flip.seek s y
    exact ⟨x,P.single h (P.read t x) a⟩
def Tracks (f : HomOf M N) := ∀ {i} [Fintype i] {x : SubAt M i} {y}, P.link x y → f.app i x = y
theorem unique (t : P.Total) {f g : HomOf M N} (a : P.Tracks f) (b : P.Tracks g) :
    f = g := by
  apply Hom.ext
  intro i _ x
  exact (a (P.read t x)).trans (b (P.read t x)).symm

#print axioms diag
#print axioms complete
#print axioms unique
end Pair

namespace Sync
def least (A B : ArithmeticGaussianGeometry) : Sync A B where
  r := Pair.common fun D : Sync A B => D.r
  l p := Pair.common fun D : Sync A B => D.l p
  s p := Pair.common fun D : Sync A B => D.s p
  cut x a D := D.cut x a
  move := by intro g i _ x y a D; exact D.move g (a D)
  red := by intro p i _ x y a D; exact D.red p (a D)
  resCut p x a D := D.resCut p x a
  resMove := by intro p g i _ x y a D; exact D.resMove p g (a D)
  frob := by intro a b p i _ x y m D; exact D.frob a b p (m D)
  sp := by intro p i _ x y a D; exact D.sp p (a D)
  base p i _ D := D.base p i
  scale := by intro p t i _ x y a b m D; exact D.scale p t a b (m D)
  action := by intro p g i _ x y a b m D; exact D.action p g a b (m D)
  glue := by intro p i _ x y a b m D; exact D.glue p a b (fun n => m n D)
  weight p x y m D := D.weight p x y fun t => m t D

def same (A : ArithmeticGaussianGeometry) : Sync A A where
  r := Pair.diagonal _
  l _ := Pair.diagonal _
  s _ := Pair.diagonal _
  cut _ _ := rfl
  move := by rintro _ _ _ _ _ rfl; rfl
  red := by rintro _ _ _ _ _ rfl; rfl
  resCut _ _ _ := rfl
  resMove := by rintro _ _ _ _ _ _ rfl; rfl
  frob := by rintro _ _ _ _ _ _ _ rfl; rfl
  sp := by rintro _ _ _ _ _ rfl; rfl
  base _ _ _ := rfl
  scale := by rintro _ _ _ _ _ _ _ _ rfl; rfl
  action := by rintro _ _ _ _ _ _ _ _ rfl; rfl
  glue := by intro p i _ x y a b e;exact LocalCore.unique_limit a b e
  weight := by
    intro p x y e
    have xy : x = y := by ext1; exact funext e
    subst y
    rfl

def Tests (A B : ArithmeticGaussianGeometry) : Prop := (least A B).Matches
theorem sufficient (D : Sync A B) (h : D.Matches) : Tests A B :=
  ⟨fun a b => h.1 (a D) (b D),fun p => fun a b => h.2.1 p (a D) (b D),fun p => fun a b => h.2.2 p (a D) (b D)⟩
theorem reflexive (A : ArithmeticGaussianGeometry) : Tests A A :=
  (same A).sufficient ⟨Pair.diag _,fun _ => Pair.diag _,fun _ => Pair.diag _⟩
theorem symmetric (h : Tests A B) : Tests B A := (least A B).flip.sufficient ((least A B).reverse h)
#print axioms least
#print axioms reflexive
#print axioms symmetric
end Sync
end AbsoluteShtuka.Recognition
