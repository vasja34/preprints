module

public import PathFactorization.Transport
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.IocMemNhdsLEFinite
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Real merger times encode full signed paths, including their nonpositive levels.
Only the off-diagonal entries are used. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open Filter Topology Set
open ArithmeticProofFramework ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ArithmeticProofFramework.RenamingMemFinsetImageTheory
open scoped Classical

abbrev Support := Finset MixedAlphabetIndex
abbrev Label := PartitionPath MixedAlphabetIndex
abbrev Word (I : Support) := SizeCarrierRestrict I

variable {X : Type}

structure Stair (P : Chain X) : Prop where
  monotone : Monotone P
  changes : AntiAntitoneLowAntiData P
  low : ∃ t, P t = ⊥
  high : ∃ t, P t = ⊤

def times (P : Chain X) (u : X × X) : ℝ :=
  if u.1 = u.2 then 0 else sInf {t | P t u.1 u.2}

theorem timed {P : Chain X} (h : Stair P) (i j : X) (t : ℝ) :
    P t i j ↔ i = j ∨ times P (i,j) < t := by
  by_cases he : i = j
  · subst j
    exact iff_of_true ((P t).refl i) (Or.inl rfl)
  simp only [he, false_or, times]
  obtain ⟨a,ha⟩ := h.low
  obtain ⟨b,hb⟩ := h.high
  have hb' : {s | P s i j}.Nonempty := ⟨b,by change P b i j; rw [hb]; trivial⟩
  have hbd : BddBelow {s | P s i j} := by
    refine ⟨a,fun s hs => le_of_not_gt fun hlt => he ?_⟩
    have hi : P a i j := h.monotone hlt.le hs
    rwa [ha] at hi
  constructor
  · intro ht
    obtain ⟨ε,hε,hz⟩ := h.changes.ioc_identity_ioc_mem_nhds_le_finite t
    have hm : t-ε/2 ∈ {s | P s i j} := by
      change P (t-ε/2) i j
      rwa [hz _ ⟨by linarith,by linarith⟩]
    exact lt_of_le_of_lt (csInf_le hbd hm) (by linarith)
  · intro ht
    obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt hb' ht
    exact h.monotone hst.le hs

def Valid (f : X × X → ℝ) : Prop :=
  (∀ i, f (i,i) = 0) ∧ (∀ i j, f (i,j) = f (j,i)) ∧
  (∀ i j k, i ≠ k → f (i,k) ≤ max (f (i,j)) (f (j,k)))

theorem valid_times {P : Chain X} (h : Stair P) : Valid (times P) := by
  refine ⟨fun i => by simp [times],?_,?_⟩
  · intro i j
    rw [times,times]
    have h₁ : {t | P t i j} = {t | P t j i} :=
      Set.ext fun t => ⟨fun h' => (P t).symm h', fun h' => (P t).symm h'⟩
    simp only [eq_comm (a:=i),h₁]
  · intro i j k hik
    by_contra! ht
    have h₁ := (timed h i j _).mpr (Or.inr (lt_of_le_of_lt (le_max_left _ _) ht))
    have h₂ := (timed h j k _).mpr (Or.inr (lt_of_le_of_lt (le_max_right _ _) ht))
    exact lt_irrefl _ (((timed h i k _).mp ((P _).trans h₁ h₂)).resolve_left hik)

theorem valid_closed : IsClosed {f : X × X → ℝ | Valid f} := by
  simp only [Valid,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
    (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

variable {f : X × X → ℝ}

@[instance_reducible] def decode (hf : Valid f) : Chain X := fun t =>
  ⟨fun i j => i = j ∨ f (i,j) < t, fun _ => Or.inl rfl, by
    intro i j h
    rw [hf.2.1 j i,eq_comm]
    exact h, by
    intro i j k h h'
    rcases h with rfl|h
    · exact h'
    rcases h' with rfl|h'
    · exact Or.inr h
    exact or_iff_not_imp_left.mpr fun hn => lt_of_le_of_lt (hf.2.2 i j k hn) (max_lt h h')⟩

theorem decode_times {P : Chain X} (h : Stair P) : decode (valid_times h) = P := by
  funext t
  exact Setoid.ext fun i j => (timed h i j t).symm

theorem decode_stair [Finite X] (hf : Valid f) : Stair (decode hf) := by
  have hi : Finite (Setoid X) :=
    Finite.of_injective (fun P : Setoid X => P.r) (by
      intro P Q h
      exact Setoid.ext fun i j => iff_of_eq (congrFun (congrFun h i) j))
  refine ⟨fun _ _ h _ _ hp => Or.imp id (fun h' => lt_of_lt_of_le h' h) hp,⟨Set.toFinite _,?_⟩,?_,?_⟩
  · intro t
    have he : ∀ᶠ s in 𝓝[≤] t, ∀ i j, f (i,j) < s ↔ f (i,j) < t := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      rcases lt_or_ge (f (i,j)) t with h|h
      · filter_upwards [Ioc_mem_nhdsLE h] with s hs using iff_of_true hs.1 h
      · filter_upwards [self_mem_nhdsWithin] with s hs using
          iff_of_false (not_lt.mpr (le_trans (show s ≤ t from hs) h)) h.not_gt
    filter_upwards [he] with s hs
    exact Setoid.ext fun i j => or_congr Iff.rfl (hs i j)
  · obtain ⟨a,ha⟩ := (finite_range f).bddBelow
    refine ⟨a,Setoid.ext fun i j => ?_⟩
    have hh : a ≤ f (i,j) := ha (mem_range_self _)
    exact or_iff_left hh.not_gt
  · obtain ⟨a,ha⟩ := (finite_range f).bddAbove
    refine ⟨a+1,Setoid.ext fun i j => iff_of_true (Or.inr ?_) trivial⟩
    exact lt_of_le_of_lt (ha (mem_range_self _)) (by linarith)
end PathFactorization
