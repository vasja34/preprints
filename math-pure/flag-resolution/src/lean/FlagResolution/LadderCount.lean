module

public import FlagResolution.Rigid

/-! # The exact number of distinct observations at a fixed number of levels -/

@[expose] public section
noncomputable section
namespace FlagResolution.Ladder
open Set

def label : Query → ℝ
  | .AB _ _ => 0
  | .A a | .B a | .T _ a _ => -a
  | .C c | .CA c _ | .CB c _ => c

theorem panel_label {a : ℝ} {q : Query} (h : q ∈ panel a) : label q = a := by
  simp only [panel,mem_insert_iff,mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [label]

theorem panel_size (a : ℝ) : (panel a).ncard = 5 := by
  unfold panel
  iterate 4 rw [ncard_insert_of_notMem (by simp)]
  simp

theorem append (v : ℕ → ℝ) (n : ℕ) :
    tests v (n+1) = tests v n ∪ insert (corner (v n) (v (n+1))) (panel (v (n+1))) := by
  have c : {e | ∃ i < n+1, e = corner (v i) (v (i+1))} =
      insert (corner (v n) (v (n+1))) {e | ∃ i < n, e = corner (v i) (v (i+1))} := by
    ext q
    simp only [mem_ofPred_eq,mem_insert_iff]
    constructor
    · rintro ⟨i,h,rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with t|rfl
      · exact Or.inr ⟨i,t,rfl⟩
      · exact Or.inl rfl
    rintro (rfl|⟨i,h,rfl⟩)
    · exact ⟨n,by omega,rfl⟩
    · exact ⟨i,by omega,rfl⟩
  rw [tests,tests,c,Finset.range_add_one,Finset.set_biUnion_insert]
  grind

theorem first (v : ℕ → ℝ) : tests v 0 = insert (.AB 0 0) (panel (v 0)) := by
  simp [tests]

theorem length {v : ℕ → ℝ} {n : ℕ} (m : Mesh v n) :
    (tests v n).Finite ∧ (tests v n).ncard = 6*(n+1) := by
  induction n with
  | zero =>
    rw [first]
    refine ⟨by simp [panel],?_⟩
    rw [ncard_insert_of_notMem (by simp [panel]) (by simp [panel]),panel_size]
  | succ n ih =>
    obtain ⟨f,r⟩ := ih ⟨m.start,fun i hi => m.inc i (by omega)⟩
    let b := insert (corner (v n) (v (n+1))) (panel (v (n+1)))
    have l : b.Finite := by simp [b,panel]
    have e : b.ncard = 6 := by
      unfold b
      rw [ncard_insert_of_notMem (by simp [panel,corner]) (by simp [panel]),
        panel_size]
    have d : Disjoint (tests v n) b := by
      apply disjoint_left.mpr
      intro q h qn
      have t : label q = v (n+1) := by
        rcases mem_insert_iff.mp qn with rfl|u
        · simp [corner,label]
        exact panel_label u
      rcases mem_insert_iff.mp h with rfl|u
      · exact (m.strict (Nat.succ_pos n) le_rfl).ne (m.start.trans t)
      rcases u with s | ⟨j,hj,rfl⟩
      · simp only [mem_iUnion] at s
        obtain ⟨j,hj,x⟩ := s
        exact (m.strict (Finset.mem_range.mp hj) le_rfl).ne ((panel_label x).symm.trans t)
      simp only [corner,label,neg_neg] at t
      exact (m.strict (Nat.succ_lt_succ hj) le_rfl).ne t
    rw [append]
    exact ⟨f.union l,by rw [ncard_union_eq d f l,r,e]; omega⟩

end FlagResolution.Ladder
