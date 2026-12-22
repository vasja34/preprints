module

public import UnaryHeights.Rebuilding.Arithmetic

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000

def Divided (M : SubmoduleSystem.{0} ℤ) : Prop :=
  ∀ n : ℤ, n ≠ 0 → Function.Bijective (fun x : M.W => n • x)

theorem own (b : Base) : Divided b.linear := fun n h => Inside.units b.typical n h

theorem scalars {A : ArithmeticGaussianGeometry} (e : Exhaustive A) (p : Nat.Primes) :
    Divided (place A p).toSubmoduleSystem := by
  obtain ⟨m,_⟩ := (rational A p e).2.exists
  intro n h
  have u : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr h)
  simpa only [Int.cast_smul_eq_zsmul] using (show Function.Bijective (fun x : (place A p).W => (n : ℚ) • x) from u.smul_bijective)

namespace Divided
variable {M N : SubmoduleSystem.{0} ℤ} {i k l : Type} [Fintype i] [Fintype k] [Fintype l]

abbrev act (M : SubmoduleSystem.{0} ℤ) (a : Matrix k i ℤ) := @arithmeticAction ℤ _ M.W _ M.mod i k _ a

theorem scale [DecidableEq i] (n : ℤ) (x : i → M.W) :
    act M (n • (1 : Matrix i i ℤ)) x = n • x := by
  rw [act,@act_identity ℤ _ M.W _ M.mod,@arithmetic_action_eq_eval ℤ _ M.W _ M.mod]
  have e : M.mod = AddCommGroup.toIntModule M.W := Subsingleton.elim _ _
  funext j
  change @SMul.smul ℤ M.W M.mod.toSMul n (x j) = n • x j
  rw [e]; rfl

omit [Fintype i] in
theorem coords (h : Divided M) (n : ℤ) (nz : n ≠ 0) :
    Function.Bijective (fun x : i → M.W => n • x) := by
  exact ⟨fun _ _ e => funext fun j => (h n nz).1 (congrFun e j),
    fun x => by
      choose y hy using fun j => (h n nz).2 (x j)
      exact ⟨y,funext hy⟩⟩

theorem tests (h : Divided M) (i : Type) [Fintype i] [DecidableEq i] (n : ℤ) (nz : n ≠ 0) :
    (⊤ : M.Sub i).map (n • (1 : Matrix i i ℤ)) = ⊤ ∧
    (⊥ : M.Sub i).comap (n • (1 : Matrix i i ℤ)) = ⊥ := by
  constructor
  · apply top_unique
    intro v _
    obtain ⟨x,rfl⟩ := (h.coords n nz).2 v
    exact spec_iff_top.mpr ⟨x,trivial,scale n x⟩
  · apply bot_unique
    intro v k
    have e : act M (n • (1 : Matrix i i ℤ)) v = 0 := k
    rw [scale] at e
    exact (h.coords n nz).1 (e.trans (smul_zero n).symm)

theorem along (h : Divided M) (f : Hom M N) : Divided N := by
  intro n nz
  let t := n • (1 : Matrix Unit Unit ℤ)
  have a : (⊤ : N.Sub Unit).map t = ⊤ := by
    simpa only [t,Hom.app_map,Hom.app_eq_top] using congrArg (f.app Unit) (h.tests Unit n nz).1
  have c : (⊥ : N.Sub Unit).comap t = ⊥ := by
    simpa only [t,Hom.app_comap,Hom.app_eq_bot] using congrArg (f.app Unit) (h.tests Unit n nz).2
  constructor
  · intro x y e
    change n • x = n • y at e
    have m : (fun _ : Unit => x-y) ∈ ((⊥ : N.Sub Unit).comap t).val := by
      change act N (n • (1 : Matrix Unit Unit ℤ)) _ = 0
      rw [scale]
      exact funext fun _ => by change n • (x-y) = 0;rw [smul_sub,e,sub_self]
    rw [c] at m
    exact sub_eq_zero.mp (congrFun (show (fun _ : Unit => x-y) = 0 from m) ())
  · intro x
    have m : (fun _ : Unit => x) ∈ ((⊤ : N.Sub Unit).map t).val := by rw [a];trivial
    obtain ⟨v,_,d⟩ := spec_iff_top.mp m
    exact ⟨v (),congrFun ((scale n v).symm.trans d) ()⟩

end Divided

end CoveredGeometry
