module

public import UnaryHeights.Extensions.Support

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Inside
variable (T : ArithmeticProofFramework.ClosedSubmoduleSystem) {i : Type} [Fintype i]

def U : AddSubgroup T.W where
  carrier := {x | ∃ D ∈ T.C Unit, (fun _ : Unit => x) ∈ D.val}
  zero_mem' := ⟨⊥,T.bot_mem' _,Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨D,d,h⟩ ⟨E,e,k⟩
    exact ⟨D ⊔ E,(T.C Unit).sup_mem d e,(D ⊔ E).val.add_mem ((le_sup_left : D ≤ D ⊔ E) h)
      ((le_sup_right : E ≤ D ⊔ E) k)⟩
  neg_mem' := by
    rintro x ⟨D,d,h⟩
    exact ⟨D,d,D.val.neg_mem h⟩

theorem least (V : AddSubgroup T.W)
    (h : ∀ D ∈ T.C Unit, ∀ x ∈ D.val, x () ∈ V) : U T ≤ V := by
  rintro x ⟨D,d,hx⟩
  exact h D d _ hx

theorem supported {S : T.Sub i} (s : S ∈ T.C i) {x} (h : x ∈ S.val) (j : i) : x j ∈ U T := by
  let t := selImpl ℤ fun _ : Unit => j
  refine ⟨S.map t,T.map_mem_C _ _ s,?_⟩
  have e : S ≤ (S.map t).comap t := comap_submodule_iff.mp le_rfl
  exact comap_submodule_iff_order_on_submodules.mp (e h)

def sectionOf (S : T.Sub i) : Set (i → U T) := {x | (fun j => (x j).val) ∈ S.val}

theorem faithful {S Y : T.Sub i} (h : S ∈ T.C i) :
    sectionOf T S ⊆ sectionOf T Y ↔ S ≤ Y := by
  constructor
  · intro d x hx
    exact d (show (fun j => (⟨x j,supported T h hx j⟩ : U T)) ∈ sectionOf T S from hx)
  · exact fun d _ hx => d hx

variable {T} {p : Nat.Primes} (ht : T.SubmoduleSystemSubCondition p.val)
include ht

theorem prime (q : Nat.Primes) : Function.Bijective (fun x : U T => q.val • x) := by
  constructor
  · intro x y e
    obtain ⟨D,d,h⟩ := (x-y).property
    let z : Unit → T.W := fun _ => (x-y).val
    have a : z ∈ ((⊥ : T.Sub Unit).comap (scalar q)).val := by
      rw [submodule_system_iff_arithmetic_action]
      change @arithmeticAction ℤ _ T.W _ T.mod Unit Unit _ (scalar q) z = 0
      funext j
      cases j
      rw [Free.eval T.toCompleteMeasuredSubmoduleSystem]
      have m : q.val • (x-y) = 0 := by rw [smul_sub,show q.val • x = q.val • y from e,sub_self]
      exact congrArg Subtype.val m
    have k : z ∈ (D ⊓ (⊥ : T.Sub Unit).comap (scalar q)).val := ⟨h,a⟩
    rw [Bound.no_kernel ht d q] at k
    have zh : z = 0 := k
    exact sub_eq_zero.mp (Subtype.ext (congrFun zh ()))
  · intro x
    obtain ⟨D,d,h⟩ := x.property
    let s : ℝ := padicValInt p.val q.val
    have e : (T.scale (-s) D).map (scalar q) = D := by
      rw [scalar,ht _ (T.scale_mem_C _ _ d) _ (Int.natCast_ne_zero.mpr q.2.ne_zero)]
      change T.scale s (T.scale (-s) D) = D
      rw [← single_eq_mul _ _ d,add_neg_cancel,s_identity d]
    rw [← e] at h
    obtain ⟨y,m,r⟩ := spec_iff_top.mp h
    exact ⟨⟨y (),_,T.scale_mem_C _ _ d,m⟩,Subtype.ext
      ((Free.eval T.toCompleteMeasuredSubmoduleSystem q y).symm.trans (congrFun r ()))⟩

theorem division (n : ℕ) (hn : n ≠ 0) : Function.Bijective (fun x : U T => n • x) := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one =>
    simp only [one_smul]
    exact ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩⟩
  | prime q h => exact prime ht ⟨q,h⟩
  | mul a b ha hb =>
    simp only [mul_smul]
    exact (ha (left_ne_zero_of_mul hn)).comp (hb (right_ne_zero_of_mul hn))

end Inside
end LocalExtensions
