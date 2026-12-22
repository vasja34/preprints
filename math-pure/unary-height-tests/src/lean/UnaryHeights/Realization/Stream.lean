module

-- Stream realization adapted from the authors’ earlier vector construction.
public import UnaryHeights.Realization.Witness

@[expose] public section

noncomputable section
namespace StreamModel
open ArithmeticProofFramework
universe u
def Stream {K : Type} [Field K] (_ : K ≃+* K) (W : Type u) := ℤ → W
namespace Stream
variable {K : Type} [Field K] (σ : K ≃+* K) (W : Type u) [AddCommGroup W] [Module K W]
instance : AddCommGroup (Stream σ W) := inferInstanceAs (AddCommGroup (ℤ → W))

def atTime {σ : K ≃+* K} {W : Type u} (x : Stream σ W) : ℤ → W := x

instance : Module K (Stream σ W) where
  smul a x := fun n => (σ ^ n : K ≃+* K) a • atTime x n
  one_smul x := by
    funext n
    change (σ ^ n : K ≃+* K) 1 • atTime x n = atTime x n
    rw [map_one,one_smul]
  mul_smul a b x := by
    funext n
    change (σ ^ n : K ≃+* K) (a * b) • atTime x n =
      (σ ^ n : K ≃+* K) a • (σ ^ n : K ≃+* K) b • atTime x n
    rw [map_mul,mul_smul]
  smul_zero a := by
    funext n
    exact smul_zero ((σ ^ n : K ≃+* K) a)
  smul_add a x y := by
    funext n
    exact smul_add ((σ ^ n : K ≃+* K) a) (atTime x n) (atTime y n)
  zero_smul x := by
    funext n
    change (σ ^ n : K ≃+* K) 0 • atTime x n = (0 : W)
    rw [map_zero,zero_smul]
  add_smul a b x := by
    funext n
    change (σ ^ n : K ≃+* K) (a + b) • atTime x n =
      (σ ^ n : K ≃+* K) a • atTime x n + (σ ^ n : K ≃+* K) b • atTime x n
    rw [map_add, add_smul]

attribute [local instance] RingHomInvPair.of_ringEquiv
def shift : Stream σ W ≃ₛₗ[(σ : K →+* K)] Stream σ W where
  toFun x := fun n => atTime x (n+1)
  invFun x := fun n => atTime x (n-1)
  left_inv x := by
    funext n
    change atTime x (n-1+1) = atTime x n
    rw [sub_add_cancel]
  right_inv x := by
    funext n
    change atTime x (n+1-1) = atTime x n
    rw [add_sub_cancel_right]
  map_add' _ _ := rfl
  map_smul' a x := by
    funext n
    change (σ ^ (n+1) : K ≃+* K) a • atTime x (n+1) =
      (σ ^ n : K ≃+* K) (σ a) • atTime x (n+1)
    rw [zpow_add, zpow_one]
    rfl

variable {W} {ι : Type}

def rows (L : ℤ → Submodule K (ι → W)) : Submodule K (ι → Stream σ W) where
  carrier := {z | ∀ n, (fun i => atTime (z i) n) ∈ L n}
  zero_mem' n := (L n).zero_mem
  add_mem' hx hy n := (L n).add_mem (hx n) (hy n)
  smul_mem' a _ hx n := (L n).smul_mem ((σ ^ n : K ≃+* K) a) (hx n)

theorem eval_exact (L : ℤ → Submodule K (ι → W)) (m : ℤ) (x : ι → W) :
    x ∈ L m ↔ ∃ z ∈ rows σ L, (fun i => atTime (z i) m) = x := by
  constructor
  · intro hx
    let z : ι → Stream σ W := fun i n => if n = m then x i else 0
    refine ⟨z, ?_, funext fun i => ite_eq_left rfl⟩
    intro n
    by_cases h : n = m
    · subst n
      simpa only [atTime,z,ite_true] using hx
    · have e : (fun i => atTime (z i) n) = (0 : ι → W) := funext fun _ => ite_eq_right h
      rw [e]
      exact (L n).zero_mem
  · rintro ⟨z,hz,rfl⟩
    exact hz m

theorem rows_inj : Function.Injective (rows σ (ι := ι) (W := W)) := by
  intro L N e
  funext m
  apply Submodule.ext
  intro x
  rw [eval_exact σ L, eval_exact σ N, e]

variable {X : Type*} (rep : X → Submodule K (ι → W)) (f : Equiv.Perm X)

def present (U : X) := rows σ (fun n => rep ((f ^ n) U))

theorem faithful (h : Function.Injective rep) : Function.Injective (present σ rep f) := by
  intro U V e
  apply h
  simpa using congrFun (rows_inj σ e) 0

theorem vector_action (U : X) (z : ι → Stream σ W) :
    (fun i => (shift σ W).toLinearMap.toFun (z i)) ∈ present σ rep f (f U) ↔ z ∈ present σ rep f U := by
  change (∀ n : ℤ, (fun i => atTime (z i) (n+1)) ∈ rep ((f ^ n) (f U))) ↔
    ∀ n : ℤ, (fun i => atTime (z i) n) ∈ rep ((f ^ n) U)
  have step (n : ℤ) : (f ^ (n+1)) U = (f ^ n) (f U) := by
    rw [zpow_add,zpow_one,Equiv.Perm.mul_apply]
  constructor
  · intro h n
    have e := h (n-1)
    rw [← step, sub_add_cancel] at e
    exact e
  · intro h n
    rw [← step]
    exact h _

end Stream

open RankConstruction ArithmeticProofFramework StreamModel.Stream
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric RingHomInvPair.of_ringEquiv

def sigma (p : Nat.Primes) : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p :=
  have : Fact p.val.Prime := ⟨p.property⟩
  frobeniusEquiv (AlgebraicClosureZMod p) p.val

theorem power (p : Nat.Primes) (a : AlgebraicClosureZMod p) : sigma p a = a ^ p.val := rfl

variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {ι : Type} [Fintype ι]

abbrev Space (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := Stream (sigma p) (A.res p).M.W

def operator (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : Space A p → Space A p :=
  (shift (sigma p) (A.res p).M.W).toLinearMap.toFun

theorem semilinear (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    Function.Bijective (operator A p) ∧
    (∀ x y, operator A p (x+y) = operator A p x + operator A p y) ∧
    (∀ a : AlgebraicClosureZMod p, ∀ x, operator A p (a • x) = a ^ p.val • operator A p x) :=
  ⟨(shift (sigma p) _).toEquiv.bijective, fun _ _ => rfl,
   fun a x => (shift (sigma p) (A.res p).M.W).map_smul' a x⟩

variable {κ : Type} [Fintype κ]
section Rows
variable {K : Type} [Field K] (σ : K ≃+* K) {W : Type} [AddCommGroup W] [Module K W]

omit [Fintype κ] in
theorem component (T : Matrix κ ι K) (z : ι → Stream σ W) (n : ℤ) :
    (fun j => atTime (arithmeticAction (Stream σ W) T z j) n) =
    arithmeticAction W (T.map (σ ^ n : K ≃+* K)) (fun i => atTime (z i) n) := by
  funext j
  let ev : Stream σ W →+ W :=
    ⟨⟨fun y => atTime y n,rfl⟩,fun _ _ => rfl⟩
  change ev (arithmeticAction (Stream σ W) T z j) = _
  rw [arithmetic_action_eq_sum, map_sum, arithmetic_action_eq_sum]
  rfl

omit [Fintype κ] in
theorem row_image (T : Matrix κ ι K) (L : ℤ → Submodule K (ι → W)) :
    (rows σ L).map (arithmeticAction (Stream σ W) T) =
    rows σ (fun n => (L n).map (arithmeticAction W (T.map (σ ^ n : K ≃+* K)))) := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨z,hz,rfl⟩ n
    exact ⟨_,hz n,(component σ T z n).symm⟩
  · intro hy
    have pick (n : ℤ) : ∃ u ∈ L n, arithmeticAction W (T.map (σ ^ n : K ≃+* K)) u =
        fun j => atTime (y j) n := hy n
    choose u hu he using pick
    let z : ι → Stream σ W := fun i n => u n i
    refine ⟨z, fun n => hu n, ?_⟩
    funext j n
    exact congrFun ((component σ T z n).trans (he n)) j

omit [Fintype κ] in
theorem row_pre (T : Matrix κ ι K) (L : ℤ → Submodule K (κ → W)) :
    (rows σ L).comap (arithmeticAction (Stream σ W) T) =
    rows σ (fun n => (L n).comap (arithmeticAction W (T.map (σ ^ n : K ≃+* K)))) := by
  apply Submodule.ext
  intro z
  change (∀ n, (fun j => atTime (arithmeticAction (Stream σ W) T z j) n) ∈ L n) ↔ _
  simp_rw [component]
  rfl

omit [Fintype ι] in
theorem row_sum (L N : ℤ → Submodule K (ι → W)) :
    rows σ L ⊔ rows σ N = rows σ (fun n => L n ⊔ N n) := by
  apply Submodule.ext
  intro z
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩ n
    exact Submodule.mem_sup.mpr ⟨_,hx n,_,hy n,rfl⟩
  · intro hz
    have pick (n : ℤ) := Submodule.mem_sup.mp (hz n)
    choose x hx y hy e using pick
    exact ⟨fun i n => x n i, fun n => hx n, fun i n => y n i, fun n => hy n,
      funext fun i => funext fun n => congrFun (e n) i⟩
end Rows

end StreamModel
