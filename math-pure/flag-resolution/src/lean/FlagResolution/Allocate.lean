module

public import FlagResolution.AffineTable
public import FlagResolution.Marks

/-! # Choosing scores that give every prescribed integral count -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Filter Topology Finset Scores

variable {S : Finset ℝ} {k : ℕ}
  (pos : ∀ a ∈ S, (0:ℝ) < a) (z : S → ℕ) (ord : Antitone z)
include pos ord

theorem choose_mark (j : Fin k) : ∃ t : ℝ, 0 < t ∧
    ∀ i : S, (j.val < z i → i.val < t) ∧ (z i ≤ j.val → t < i.val) := by
  let s := insert 0 ((univ.filter (fun i : S => j.val < z i)).image Subtype.val)
  have zero : 0 ∈ s := mem_insert_self _ _
  let u := s.max' ⟨0,zero⟩
  have l : 0 ≤ u := le_max' _ _ zero
  have h (i : S) (e : z i ≤ j.val) : u < i.val := by
    apply (max'_lt_iff _ _).mpr
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact pos _ i.property
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    by_contra! h
    exact (mem_filter.mp hb).2.not_ge ((ord h).trans e)
  have q : ∀ᶠ t in 𝓝[>] u, ∀ i : S, z i ≤ j.val → t < i.val := by
    apply eventually_all.mpr
    intro i
    by_cases a : z i ≤ j.val
    · filter_upwards [Ioo_mem_nhdsGT (h i a)] with t ht _
      exact ht.2
    · exact Eventually.of_forall fun _ e => (a e).elim
  obtain ⟨t,ht,e⟩ := (q.and self_mem_nhdsWithin).exists
  have r : u < t := e
  refine ⟨t,l.trans_lt r,fun i => ⟨fun hi => lt_of_le_of_lt (le_max' s _ ?_) r,ht i⟩⟩
  exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)

theorem marks (hk : 0 < k) (b : ∀ i, z i ≤ k) :
    ∃ v : Fin k → ℝ, (paired v).frac 0 = 1/2 ∧ ∀ i : S,
      (paired v).frac i = (z i:ℝ)/(2*k) ∧ (paired v).frac (-i.val) = 1-(z i:ℝ)/(2*k) := by
  choose v pv hv using (fun j : Fin k => choose_mark pos z ord j)
  have m : (0:ℝ) < k := by exact_mod_cast hk
  have f (a y : ℝ) : (paired v).frac a = y ↔
      (k:ℝ) + ((∑ j, credit (v j) a:ℤ):ℝ) = (2*k)*y := by
    rw [credit_total,Spectrum.frac]
    push_cast
    field_simp
    constructor <;> intro e <;> linarith
  refine ⟨v,?_,fun i => ?_⟩
  · have l (j : Fin k) : credit (v j) 0 = 0 := by
      simp [credit,below,(pv j).not_gt,neg_neg_of_pos (pv j)]
    rw [f]
    simp_rw [l]
    simp
    ring
  have e (j : Fin k) : credit (v j) i = (if j.val < z i then 1 else 0)-1 ∧
      credit (v j) (-i.val) = -((if j.val < z i then 1 else 0)-1) := by
    have p := pv j
    have t := pos _ i.property
    unfold credit below
    by_cases a : j.val < z i
    · have h := (hv j i).1 a
      split_ifs <;> first | norm_num; done | linarith
    · have h := (hv j i).2 (le_of_not_gt a)
      split_ifs <;> first | norm_num; done | linarith
  rw [f,f]
  simp_rw [fun j => (e j).1,fun j => (e j).2,sum_neg_distrib,sum_sub_distrib,
    Build.Path.count _ _ (b i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  push_cast
  constructor <;> field_simp <;> ring

end FlagResolution.Cells
