import Klein.Hole

/-! Keep the genuinely minimal failures. Deletion witnesses alone are insufficient. -/
namespace Klein
universe u v
variable {G : Type u} {X : Type v} [Group G] [MulAction G X] {n k : ℕ}

structure Circuit (G : Type u) (X : Type v) [Group G] [MulAction G X] (n : ℕ) where
  x : Fin n → X
  y : Fin n → X
  g : Fin n → G
  hit : ∀ i j, i ≠ j → g i • x j = y j
  blocked : ¬ ∃ a : G, ∀ j, a • x j = y j

theorem failure_iff_circuit :
    ¬ RCLe G X k ↔ ∃ m, k < m ∧ Nonempty (Circuit G X m) := by
  classical
  constructor
  · intro bad
    rw [rc_iff_sufficient] at bad
    unfold Sufficient at bad
    push Not at bad
    obtain ⟨b,hb,p,hp,block⟩ := bad
    let r := Step (G:=G) (X:=X)
    let F := (Finset.univ : Finset (Fin b)).powerset.filter fun s => ¬ Realizes r p s
    have ne : F.Nonempty := by
      refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by exact le_rfl),?_⟩⟩
      rintro ⟨g,hg⟩
      obtain ⟨i,hi⟩ := block g
      exact hi (hg i (Finset.mem_univ i))
    obtain ⟨s,hs,minimal⟩ := Finset.exists_min_image F Finset.card ne
    have no := (Finset.mem_filter.mp hs).2
    have big : k < s.card := lt_of_not_ge fun le =>
      no (hp.smaller (by simpa using hb) s le)
    let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    have sub (i : Fin s.card) : Realizes r p (s.erase (e i).val) := by
      by_contra fail
      have h := minimal _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),fail⟩)
      exact (Finset.card_lt_card (Finset.erase_ssubset (e i).property)).not_ge h
    unfold Realizes at sub
    choose g hg using sub
    refine ⟨s.card,big,⟨⟨fun i => (p (e i)).1,fun i => (p (e i)).2,g,?_,?_⟩⟩⟩
    · intro i j ne'
      exact hg i _ (Finset.mem_erase.mpr
        ⟨fun eq => ne' (e.injective (Subtype.ext eq.symm)),(e j).property⟩)
    · rintro ⟨a,ha⟩
      apply no
      refine ⟨a, fun i hi => ?_⟩
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      have eq := ha j
      rw [hj] at eq
      exact eq
  · rintro ⟨m,big,⟨w⟩⟩ h
    apply w.blocked
    apply h m big.le w.x w.y
    intro s hs
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s:=s) (t:=Finset.univ) (by simpa [hs] using big)
    exact ⟨w.g i,fun j hj => w.hit i j (by rintro rfl; exact hi hj)⟩

namespace Circuit
variable (w : Circuit G X n)

theorem miss (i : Fin n) : w.g i • w.x i ≠ w.y i := by
  intro e
  apply w.blocked
  refine ⟨w.g i, fun j => ?_⟩
  by_cases h : i = j
  · subst j
    exact e
  · exact w.hit i j h

theorem two_outside (big : 3 < n) (i j : Fin n) :
    ∃ k l : Fin n, k ≠ l ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l := by
  let t : Finset (Fin n) := {i,j}
  have a : t.card ≤ 2 := Finset.card_le_two
  have b := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t)
  rw [Finset.card_univ,Fintype.card_fin] at b
  obtain ⟨k,hk,l,hl,kl⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ \ t).card by omega)
  simp only [t,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at hk hl
  exact ⟨k,l,kl,Ne.symm hk.2.1,Ne.symm hk.2.2,Ne.symm hl.2.1,Ne.symm hl.2.2⟩

theorem x_inj (big : 2 < n) : Function.Injective w.x := by
  intro i j e
  by_contra ne
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s:={i,j}) (t:=Finset.univ) (lt_of_le_of_lt Finset.card_le_two (by simpa using big))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  have f : w.y i = w.y j := by rw [← w.hit k i hk.1, ← w.hit k j hk.2, e]
  exact w.miss i (by rw [e,f,w.hit i j ne])

end Circuit

/-- Each non-root witness moves the root and its own point, fixing
the other displayed points. A single move at the root is impossible. -/
structure Star (G : Type u) (X : Type v) [Group G] [MulAction G X] (n : ℕ) where
  p : Fin n
  x : Fin n → X
  z : Fin n → X
  g : Fin n → G
  inj : Function.Injective x
  distinct : ∀ i, x i ≠ z i
  unit : g p = 1
  other : ∀ i j, i ≠ j → p ≠ j → g i • x j = x j
  root : ∀ i, i ≠ p → g i • x p = z p
  own : ∀ i, i ≠ p → g i • x i = z i
  no_single : ¬ ∃ a : G, a • x p = z p ∧ ∀ j, p ≠ j → a • x j = x j

def Circuit.star (w : Circuit G X n) (big : 2 < n) (p : Fin n) : Star G X n where
  p := p
  x := w.x
  z := fun i => (w.g p)⁻¹ • (if p = i then w.y p else w.g i • w.x i)
  g := fun i => (w.g p)⁻¹ * w.g i
  inj := w.x_inj big
  distinct := by
    intro i eq
    rw [eq_comm, inv_smul_eq_iff] at eq
    split at eq
    · subst i
      exact w.miss p eq.symm
    · rename_i h
      exact w.miss i (eq.trans (w.hit p i h))
  unit := inv_mul_cancel _
  other := by
    intro i j ij pj
    rw [mul_smul,w.hit i j ij,← w.hit p j pj,inv_smul_smul]
  root := by
    intro i ip
    rw [mul_smul,w.hit i p ip,ite_eq_left rfl]
  own := by
    intro i ip
    rw [mul_smul,ite_eq_right ip.symm]
  no_single := by
    rintro ⟨a,ha,fix⟩
    apply w.blocked
    refine ⟨w.g p * a,fun j => ?_⟩
    rw [mul_smul]
    by_cases h : p = j
    · subst j
      rw [ha,ite_eq_left rfl,smul_inv_smul]
    · rw [fix j h,w.hit p j h]

def Star.circuit (s : Star G X n) : Circuit G X n where
  x := s.x
  y := fun i => if s.p = i then s.z s.p else s.x i
  g := s.g
  hit := by
    intro i j ij
    split
    · rename_i h
      subst j
      exact s.root i ij
    · exact s.other i j ij (by assumption)
  blocked := by
    rintro ⟨a,ha⟩
    exact s.no_single ⟨a, by simpa using ha s.p, fun j hj => by simpa [hj] using ha j⟩

theorem failure_iff_star (hk : 2 ≤ k) :
    ¬RCLe G X k ↔ ∃ m, k < m ∧ Nonempty (Star G X m) := by
  rw [failure_iff_circuit]
  exact ⟨fun ⟨m,h,⟨w⟩⟩ => ⟨m,h,⟨w.star (hk.trans_lt h) ⟨0,by omega⟩⟩⟩,
    fun ⟨m,h,⟨w⟩⟩ => ⟨m,h,⟨w.circuit⟩⟩⟩

end Klein
