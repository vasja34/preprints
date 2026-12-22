module

public import Borrowing.DyadicLimits

@[expose] public section

/-! Fill the other dimensions to obtain a counterexample indexed by every rank. -/
noncomputable section
namespace Borrowing
open Real Filter Topology
open scoped Classical

def allShells (n : ℕ) [NeZero n] : Catalyst n :=
  if h : ∃ k : ℕ, 2^(k+1) = n then
    Eq.ndrec (motive:=Catalyst) (dyadic h.choose) h.choose_spec
  else rearrange (sine n)

theorem on_powers (k : ℕ) : allShells (2^(k+1)) = dyadic k := by
  have he : ∃ j : ℕ, (2:ℕ)^(j+1) = 2^(k+1) := ⟨k,rfl⟩
  have hc := Nat.pow_right_injective (by decide : (2:ℕ) ≤ 2) he.choose_spec
  have hv : he.choose = k := Nat.succ.inj hc
  rw [allShells,dite_eq_left he]
  have ht (j : ℕ) (hj : j = k) (he : (2:ℕ)^(j+1) = 2^(k+1)) :
      Eq.ndrec (motive:=Catalyst) (dyadic j) he = dyadic k := by subst j; rfl
  exact ht _ hv he.choose_spec

theorem all_ordered (n : ℕ) [NeZero n] : Antitone (allShells n) := by
  by_cases h : ∃ k : ℕ, 2^(k+1) = n
  · obtain ⟨k,rfl⟩ := h
    rw [on_powers]
    exact rearrange_ordered _
  rw [allShells,dite_eq_right h]
  exact rearrange_ordered _

theorem all_double :
    Tendsto (fun n : ℕ => log (n+1:ℕ)*copyError (allShells (n+1)) 2) atTop (𝓝 (π*log 2)) := by
  have hs := (borrowing_limits (uniform 2)).2
  rw [uniform_entropy,Nat.cast_ofNat] at hs
  rw [tendsto_def]
  intro s h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually h)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (dyadic_double.eventually h)
  apply eventually_atTop.mpr
  refine ⟨max N (2^(K+1)),fun n hn => ?_⟩
  change log (n+1:ℕ)*copyError (allShells (n+1)) 2 ∈ s
  obtain ⟨ha,hb⟩ := max_le_iff.mp hn
  by_cases he : ∃ k : ℕ, 2^(k+1) = n+1
  · obtain ⟨k,hk⟩ := he
    have h1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^(K+1) ≤ 2^(k+1) by omega)
    have ht (m : ℕ) [NeZero m] (hm : 2^(k+1) = m) :
        log m * copyError (allShells m) 2 ∈ s := by
      subst m
      rw [on_powers]
      exact hK k (by omega)
    exact ht _ hk
  rw [allShells,dite_eq_right he,rearrange_copy]
  exact hN n ha

theorem all_obstruction :
    ¬ Tendsto (fun n : ℕ => profileLoss (allShells (n+1))) atTop (𝓝 0) := by
  intro h
  apply dyadic_obstruction
  refine (h.comp ((tendsto_sub_atTop_nat 1).comp dyadic_rank_limit)).congr'
    (Eventually.of_forall fun k => ?_)
  have ht (m : ℕ) [NeZero m] (hm : m = 2^(k+1)) :
      profileLoss (allShells m) = profileLoss (dyadic k) := by
    subst m
    rw [on_powers]
  exact ht (2^(k+1)-1+1) (Nat.sub_add_cancel (Nat.one_le_of_lt (by positivity)))

end Borrowing
