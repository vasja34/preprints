module

public import FlagResolution.LadderCount
public import FlagResolution.Attain

/-! # A ladder that requires the full dimension bound -/

@[expose] public section
noncomputable section
namespace FlagResolution.Chains
open Finset

def reverse (n i : ℕ) := level 1 (2^n) (2^(n-i))

theorem reverse_mesh (n : ℕ) : Mesh (reverse n) n := by
  refine ⟨by simp [reverse,level],?_⟩
  intro i h
  have k : n-(i+1)<n-i := by omega
  simp only [reverse,level,mul_one,sub_lt_sub_iff_left,Nat.cast_lt]
  exact exp_lt k

theorem covered (n : ℕ) :
    tests 1 (2^n) (doubles n) ⊆ Ladder.tests (reverse n) n := by
  let v := reverse n
  have p (i : ℕ) (hi : i ≤ n) : Ladder.panel (v i) ⊆ Ladder.tests v n :=
    fun _ hm => Set.mem_insert_of_mem _ (Or.inl (Set.mem_iUnion.mpr
      ⟨i,Set.mem_iUnion.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hm⟩⟩))
  have c (i : ℕ) (hi : i < n) : Ladder.corner (v i) (v (i+1)) ∈ Ladder.tests v n :=
    Set.mem_insert_of_mem _ (Or.inr ⟨i,hi,rfl⟩)
  intro q h
  change q ∈ Ladder.tests v n
  rcases Set.mem_insert_iff.mp h with rfl|u
  · apply p n le_rfl
    simp [Ladder.panel,v,reverse]
  rcases u with a|b
  · have e := p 0 (Nat.zero_le _)
    rw [show v 0 = 0 from (reverse_mesh n).start] at e
    rcases Set.mem_insert_iff.mp a with rfl|s
    · exact Set.mem_insert _ _
    apply e
    simp only [Ladder.panel,neg_zero]
    exact Set.mem_insert_of_mem _ s
  simp only [Set.mem_iUnion] at b
  obtain ⟨j,hj,l⟩ := b
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have z := mem_range.mp hi
  let d := n-(i+1)
  have y : d < n := by unfold d; omega
  have a : v d = level 1 (2^n) (2^i+2^i) := by
    simp [v,reverse,show n-d=i+1 by unfold d; omega,pow_succ,mul_two]
  have s : v (d+1) = level 1 (2^n) (2^i) := by
    simp [v,reverse,show n-(d+1)=i by unfold d; omega]
  simp only [step,stepTests,← a,← s,Set.mem_insert_iff,Set.mem_singleton_iff] at l
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl
  · exact c d y
  · exact p d y.le (by simp [Ladder.panel])
  all_goals exact p (d+1) y (by simp [Ladder.panel])

theorem certified (n : ℕ) {P : Law} {δ : ℝ}
    (e : Close P.mean (flat Q) δ (Ladder.tests (reverse n) n)) :
    2*((2^n:ℕ):ℝ)*(Q (((2^n:ℕ):ℝ)-1) - n*Q (2^n) - 6*((n:ℝ)+1)*δ) ≤ P.tail (2*2^n) := by
  have a := robust (by norm_num : (0:ℝ) < 1) gaussian_half (doubles_plan n) (e.subset (covered n))
  simpa only [(distinct n).2,mul_one,Nat.cast_pow,Nat.cast_ofNat] using a

theorem sharp_ladder (n : ℕ) :
    IsLeast {D | ∃ P : Law, Build.fits (reverse n) n P ∧ P.capped D} (2^(n+1)) := by
  obtain ⟨P,f,_,d,_⟩ := Build.attained (reverse_mesh n) ℚ
  refine ⟨⟨P,f,d⟩,?_⟩
  rintro D ⟨L,m,r⟩
  have e : Close L.mean (flat Q) 0 (Ladder.tests (reverse n) n) :=
    fun i hi => by rw [m _ hi,sub_self,abs_zero]
  have a := certified n e
  rw [mul_zero,sub_zero] at a
  rw [pow_succ']
  have b := chain_positive (2^n) n Nat.lt_two_pow_self
  rw [Nat.cast_pow,Nat.cast_ofNat] at b a
  exact tail_forces (b.trans_le a) r

end FlagResolution.Chains
