module

public import GaussianGroups.Counters

@[expose] public section
noncomputable section
namespace GaussianGroups

variable {ι L : Type*} [Fintype ι] [CompleteLattice L]

/-- Sum of cuts at heights with sum at least t. Full nonpositive cuts
    allow either height to be negative without changing this formula. -/
def addCuts (F G : ℝ → L) (t : ℝ) :=
  ⨆ x : ℝ, ⨆ y : ℝ, ⨆ _ : t ≤ x+y, F x ⊓ G y

def named (P : ι → L) (u : ι → ℝ) (t : ℝ) :=
  if t ≤ 0 then ⊤ else (above u t).sup P

def move (c : ℝ) (F : ℝ → L) (t : ℝ) := F (t-c)

theorem at_node {F G : ℝ → L} {x y t : ℝ} (h : t ≤ x+y) :
    F x ⊓ G y ≤ addCuts F G t :=
  le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h le_rfl))

theorem add_mono {F G X Y : ℝ → L} (fx : F ≤ X) (gy : G ≤ Y) :
    addCuts F G ≤ addCuts X Y := by
  intro t
  refine iSup_le (fun x => iSup_le (fun y => iSup_le (fun h => ?_)))
  exact (inf_le_inf (fx x) (gy y)).trans (at_node h)

theorem line_below (P : ι → L) {u : ι → ℝ} {i : ι} {s : ℝ} (h : s ≤ u i) :
    P i ≤ named P u s := by
  unfold named
  split
  · exact le_top
  · exact Finset.le_sup (f := P) ((above_iff _ _ _).mpr h)

theorem named_mono (P : ι → L) {s t : ℝ} {u v : ι → ℝ} (hs : s ≤ t) (hv : u ≤ v) :
    named P u t ≤ named P v s := by
  by_cases h : s ≤ 0
  · simp [named,h]
  rw [named,ite_eq_right (show ¬ t ≤ 0 by linarith)]
  refine Finset.sup_le (fun i hi => line_below P ?_)
  exact hs.trans (((above_iff _ _ _).mp hi).trans (hv i))

/-- A lower flag for every tree, including trees in which labels recur. -/
theorem named_add (P : ι → L) (u v : ι → ℝ) :
    named P (u+v) ≤ addCuts (named P u) (named P v) := by
  intro t
  by_cases ht : t ≤ 0
  · have h := at_node (F := named P u) (G := named P v)
      (show t ≤ 0+0 by linarith)
    simpa [named,ht] using h
  rw [named,ite_eq_right ht]
  refine Finset.sup_le fun i hi => ?_
  have q : t ≤ u i + v i := (above_iff (u+v) t i).mp hi
  exact (le_inf (line_below P le_rfl) (line_below P le_rfl)).trans (at_node q)

theorem trim_above (P : ι → L) {u : ι → ℝ} {t c : ℝ}
    (nonneg : ∀ i, 0 ≤ u i) (ht : 0 ≤ t) :
    move c (named P u) ≤ move (c+t) (named P (trim u t)) := by
  intro s
  unfold move
  by_cases h : s ≤ c+t
  · simp [named,sub_nonpos.mpr h]
  rw [named,ite_eq_right (show ¬ s-c ≤ 0 by linarith)]
  refine Finset.sup_le fun i hi => line_below P ?_
  have b := (trim_bounds nonneg ht i).2.2
  linarith [(above_iff u (s-c) i).mp hi]

variable [DecidableEq ι]

/-- On any support of at most h lines a simultaneous coordinate basis
    identifies intersections of coordinate spans with common coordinates. -/
def localSplitting (P : ι → L) (h : ℕ) :=
  ∀ S T : Finset ι, (S ∪ T).card ≤ h → S.sup P ⊓ T.sup P ≤ (S ∩ T).sup P

theorem sparse_sum {P : ι → L} {h : ℕ} (splitP : localSplitting P h)
    {u v : ι → ℝ} {c d : ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (size : (active u ∪ active v).card ≤ h) :
    addCuts (move c (named P u)) (move d (named P v)) ≤
      move (c+d) (named P (u+v)) := by
  intro t
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
  unfold move
  by_cases hx : x ≤ c
  · exact inf_le_right.trans (named_mono P (by linarith)
      (show v ≤ u+v from fun i => le_add_of_nonneg_left (hu i)))
  by_cases hy : y ≤ d
  · exact inf_le_left.trans (named_mono P (by linarith)
      (show u ≤ u+v from fun i => le_add_of_nonneg_right (hv i)))
  have sub : above u (x-c) ∪ above v (y-d) ⊆ active u ∪ active v := by
    intro i hi
    simp only [Finset.mem_union,above_iff,active_iff] at hi ⊢
    rcases hi with hi|hi
    · left; linarith
    · right; linarith
  rw [named,ite_eq_right (show ¬ x-c ≤ 0 by linarith),named,ite_eq_right (show ¬ y-d ≤ 0 by linarith)]
  apply le_trans (splitP _ _ ((Finset.card_le_card sub).trans size))
  refine Finset.sup_le fun i hi => line_below P ?_
  simp only [Finset.mem_inter,above_iff] at hi
  rw [Pi.add_apply]
  linarith [hi.1,hi.2]

end GaussianGroups
