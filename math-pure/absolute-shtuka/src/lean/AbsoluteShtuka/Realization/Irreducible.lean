module

public import AbsoluteShtuka.Realization.Internal

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization.Domain
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem LocalCore
set_option maxHeartbeats 1600000
variable {T : ClosedSubmoduleSystem} {i : Type} [Fintype i]

def imagePair (R : Pair (model T)) : Pair T where
  lat j _ := imageL T (R.lat j)
  cl j _ := imageL T (R.cl j)
  small := by rintro j _ _ ⟨X,h,rfl⟩; exact R.small j h
  inside := by rintro j _ _ ⟨X,h,rfl⟩; exact R.inside j h
  sub := by rintro j _ _ ⟨X,h,rfl⟩; exact ⟨X,R.sub j h,rfl⟩
  basic j _ := ⟨_,R.basic j,rfl⟩
  inv := by
    rintro _ _ _ _ t _ ⟨X,h,rfl⟩ _ ⟨Y,k,rfl⟩
    exact ⟨_,R.inv t X h Y k,rfl⟩
  add := by
    rintro _ _ _ _ t _ ⟨X,h,rfl⟩ _ ⟨Y,k,rfl⟩
    exact ⟨_,R.add t X h Y k,rfl⟩
  split := by
    intro j l _ _ _ t s e
    constructor
    · rintro _ ⟨X,h,rfl⟩
      exact ⟨_,(R.split t s e).1 X h,rfl⟩
    · rintro _ ⟨X,h,rfl⟩
      exact ⟨_,(R.split t s e).2 X h,rfl⟩
  sum := by
    rintro _ _ _ _ _ ⟨X,h,rfl⟩ _ ⟨Y,k,rfl⟩
    exact ⟨_,R.sum X h Y k,rfl⟩
  closed := image_closed R
  shift := by
    rintro t j _ _ ⟨X,h,rfl⟩
    exact ⟨_,R.shift t X h,scale_up T t X (R.inside j (R.sub j h))⟩
  zero j _ := ⟨_,R.zero j,rfl⟩
  map := by
    rintro _ _ _ _ t _ ⟨X,h,rfl⟩
    exact ⟨_,R.map t X h,rfl⟩
  pull := by
    rintro _ _ _ _ t _ ⟨X,h,rfl⟩ _ ⟨Y,k,rfl⟩
    exact ⟨_,R.pull t X h Y k,rfl⟩
  diag := by
    rintro _ _ _ _ _ ⟨X,h,rfl⟩ _ ⟨Y,k,rfl⟩
    exact ⟨_,R.diag X h Y k,rfl⟩
  scale := by
    rintro t j _ _ ⟨X,h,rfl⟩
    exact ⟨_,R.scale t X h,scale_up T t X (R.inside j h)⟩
  thicken := by
    rintro t j _ _ ⟨X,h,rfl⟩
    exact ⟨_,R.thicken t X h,approx T t X⟩
  limit := image_limit R

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
def rise (R : Allowed (restrict A) p) : Allowed A p where
  toPair := imagePair (T:=place A p) R.toPair
  points S := ⟨_,R.points S,rfl⟩
  action := by
    rintro g j _ _ ⟨X,h,rfl⟩
    exact ⟨_,R.action g X h,moves (A.localAct p) g (R.inside j h)⟩

def lower (R : Allowed (shrink A) p) : Allowed A p where
  lat := R.lat
  cl := R.cl
  small i _ := (R.small i).trans ((LocalCore.least A p).small i)
  inside i _ := (R.inside i).trans ((LocalCore.least A p).inside i)
  sub := R.sub
  basic := R.basic
  inv := R.inv
  add := R.add
  split := R.split
  sum := R.sum
  closed := R.closed
  shift := R.shift
  zero := R.zero
  map := R.map
  pull := R.pull
  diag := R.diag
  scale := R.scale
  thicken := R.thicken
  limit := R.limit
  points := R.points
  action := R.action

def reduce := restrict (shrink A)

def NoSmaller : Prop :=
  (∀ (R : Allowed A p) (i) [Fintype i], R.lat i = (place A p).L i ∧ R.cl i = (place A p).C i) ∧
  ∀ (D : Family (place A p)) (i) [Fintype i], D.parts i = Set.univ

theorem minimal_local : NoSmaller (reduce A) p := by
  refine ⟨?_,no_domain (place (shrink A) p)⟩
  intro R j _
  let U := lower A p (rise (shrink A) p R)
  have le := LocalCore.minimal A p U j
  constructor
  · refine le_antisymm (R.small j) fun X h => ?_
    obtain ⟨Y,m,e⟩ := le.1 (show up (place (shrink A) p) X ∈ (LocalCore.least A p).lat j from h)
    exact inject _ e ▸ m
  · refine le_antisymm (R.inside j) fun X h => ?_
    obtain ⟨Y,m,e⟩ := le.2 (show up (place (shrink A) p) X ∈ (LocalCore.least A p).cl j from h)
    exact inject _ e ▸ m

#print axioms imagePair
#print axioms reduce
#print axioms minimal_local
end AbsoluteShtuka.Realization.Domain
