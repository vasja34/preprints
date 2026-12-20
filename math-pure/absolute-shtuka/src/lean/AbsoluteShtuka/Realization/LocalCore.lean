module

public import AbsoluteShtuka.Realization.Existence

@[expose] public section


/- Compute the least pair (Lat, Cl) in a fixed ambient local model.
   Uniqueness of coherent limits is the point that makes intersection work. -/
noncomputable section
namespace AbsoluteShtuka.Realization.LocalCore
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Filter Topology
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem unique_limit {S U : T.Sub ι} (h : S ∈ T.C ι) (k : U ∈ T.C ι)
    (eq : ∀ n : ℕ, T.subInProof n S = T.subInProof n U) : S = U := by
  refine le_antisymm (s_bound h k fun n => ?_) (s_bound k h fun n => ?_)
  · rw [← eq]; exact le_sup_left
  · rw [eq]; exact le_sup_left

structure Pair (T : ClosedSubmoduleSystem) where
  lat : ∀ ι [Fintype ι], Sublattice (T.Sub ι)
  cl : ∀ ι [Fintype ι], Sublattice (T.Sub ι)
  small : ∀ ι [Fintype ι], lat ι ≤ T.L ι
  inside : ∀ ι [Fintype ι], cl ι ≤ T.C ι
  sub : ∀ ι [Fintype ι], lat ι ≤ cl ι
  basic : ∀ ι [Fintype ι], T.o.pow ι ∈ lat ι
  inv : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ A ∈ lat ι, ∀ B ∈ lat κ,
    A ⊓ B.comap t ∈ lat ι
  add : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ A ∈ lat ι, ∀ B ∈ lat κ,
    A.map t ⊔ B ∈ lat κ
  split : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ), t * s = 1 → (∀ A ∈ lat ι, A.map t ∈ lat κ) ∧
      ∀ A ∈ lat ι, A.comap s ∈ lat κ
  sum : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ lat ι, ∀ B ∈ lat κ, A.directSum B ∈ lat (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → T.Sub ι) B, (∀ n, A n ∈ lat ι) →
    Tendsto (fun n => T.rel (A n) B + T.rel B (A n)) atTop (𝓝 0) → B ∈ lat ι
  shift : ∀ t {ι} [Fintype ι], ∀ A ∈ lat ι, T.scale t A ∈ lat ι
  zero : ∀ ι [Fintype ι], ⊥ ∈ cl ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ A ∈ cl ι, A.map t ∈ cl κ
  pull : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ A ∈ cl ι, ∀ B ∈ cl κ,
    A ⊓ B.comap t ∈ cl ι
  diag : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ cl ι, ∀ B ∈ cl κ, A.directSum B ∈ cl (ι ⊕ κ)
  scale : ∀ t {ι} [Fintype ι], ∀ A ∈ cl ι, T.scale t A ∈ cl ι
  thicken : ∀ t {ι} [Fintype ι], ∀ A ∈ cl ι, T.subInProof t A ∈ lat ι
  limit : ∀ {ι} [Fintype ι] (S : ℕ → T.Sub ι), (∀ n, S n ∈ lat ι) →
    (∀ n, S n = T.subInProof n (S (n+1))) → ∃ X ∈ cl ι, ∀ n : ℕ, T.subInProof n X = S n

def full (T : ClosedSubmoduleSystem) : Pair T where
  lat := T.L
  cl := T.C
  small _ _ := le_rfl
  inside _ _ := le_rfl
  sub := T.L_le_C
  basic := T.pow_mem
  inv := T.inf_comap_mem
  add := T.map_sup_mem
  split := T.map_mem'
  sum := T.directSum_mem
  closed := T.closed
  shift t _ _ A h := by rw [T.scale_eq_shift_neg t ⟨A,h⟩]; exact (T.shift (-t) _ ⟨A,h⟩).2
  zero := T.bot_mem'
  map := T.map_mem_C
  pull := T.inf_comap_mem_C
  diag := T.directSum_mem_C
  scale := T.scale_mem_C
  thicken := T.sup_scale_mem_L
  limit := T.limit

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
abbrev place := (A.pl p).T
structure Allowed extends Pair (place A p) where
  points : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.realize p S ∈ cl ι
  action : ∀ g {ι} [Fintype ι], ∀ U ∈ cl ι, (A.localAct p).app g U ∈ cl ι

def ambient : Allowed A p where
  toPair := full _
  points S := (A.isPure_and_localRank_eq_rank p S).1.1
  action := (A.localAct p).mem

def lat (i : Type) [Fintype i] : Sublattice ((place A p).Sub i) where
  carrier := {X | ∀ R : Allowed A p, X ∈ R.lat i}
  supClosed' := fun _ h _ k R => (R.lat i).sup_mem (h R) (k R)
  infClosed' := fun _ h _ k R => (R.lat i).inf_mem (h R) (k R)

def cl (i : Type) [Fintype i] : Sublattice ((place A p).Sub i) where
  carrier := {X | ∀ R : Allowed A p, X ∈ R.cl i}
  supClosed' := fun _ h _ k R => (R.cl i).sup_mem (h R) (k R)
  infClosed' := fun _ h _ k R => (R.cl i).inf_mem (h R) (k R)

def least : Allowed A p where
  lat := lat A p
  cl := cl A p
  small _ _ _ h := h (ambient A p)
  inside _ _ _ h := h (ambient A p)
  sub i _ _ h R := R.sub i (h R)
  basic i _ R := R.basic i
  inv t _ h _ k R := R.inv t _ (h R) _ (k R)
  add t _ h _ k R := R.add t _ (h R) _ (k R)
  split t s e :=
    ⟨fun _ h R => (R.split t s e).1 _ (h R),fun _ h R => (R.split t s e).2 _ (h R)⟩
  sum _ h _ k R := R.sum _ (h R) _ (k R)
  closed X B h d R := R.closed X B (fun n => h n R) d
  shift t _ _ _ h R := R.shift t _ (h R)
  zero i _ R := R.zero i
  map t _ h R := R.map t _ (h R)
  pull t _ h _ k R := R.pull t _ (h R) _ (k R)
  diag _ h _ k R := R.diag _ (h R) _ (k R)
  scale t _ _ _ h R := R.scale t _ (h R)
  thicken t _ _ _ h R := R.thicken t _ (h R)
  limit := by
    intro i _ X h e
    obtain ⟨U,m,u⟩ := (place A p).limit X (fun n => h n (ambient A p)) e
    refine ⟨U,?_,u⟩
    intro R
    obtain ⟨V,k,v⟩ := R.limit X (fun n => h n R) e
    have eq := unique_limit m (R.inside i k) fun n => (u n).trans (v n).symm
    exact eq.symm ▸ k
  points S R := R.points S
  action g _ _ _ h R := R.action g _ (h R)

theorem minimal (R : Allowed A p) (i : Type) [Fintype i] :
    (least A p).lat i ≤ R.lat i ∧ (least A p).cl i ≤ R.cl i :=
  ⟨fun _ h => h R, fun _ h => h R⟩

#print axioms unique_limit
#print axioms least
#print axioms minimal
end AbsoluteShtuka.Realization.LocalCore
