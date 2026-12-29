module

public import FlagResolution.Copies

/-! # Changing one tail probability at a time without changing the readings -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window.Deck

variable {K : Type} [Field K]

def split (d : Deck K) {k : ℕ} (u : k ≤ 4) {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) : Deck K where
  Index := d.Index × Bool
  mass j := d.mass j.1 * if j.2 then t else 1-t
  draw j := if j.2 then promote k (d.draw j.1) else d.draw j.1
  field j := by split <;> simp [promoted_field,d.field]
  limit j := by
    have m := d.limit j.1
    split
    · rw [promoted_dim]; split <;> omega
    · exact m
  nn j := mul_nonneg (d.nn j.1) (by split; exact p; exact sub_nonneg.mpr q)
  total := by
    apply Eq.trans _ d.total
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp
    ring

variable (d : Deck K) {k : ℕ} (u : k ≤ 4) {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1)

theorem split_value (f g : Draw → ℝ) (e : ∀ j, f (promote k (d.draw j)) = g (d.draw j)) :
    (d.split u p q).expect f = (1-t)*d.expect f + t*d.expect g := by
  change (∑ j : d.Index × Bool, (d.mass j.1 * if j.2 then t else 1-t) *
    f (if j.2 then promote k (d.draw j.1) else d.draw j.1)) = _
  rw [Fintype.sum_prod_type]
  simp only [expect,Fintype.sum_bool,Bool.false_eq_true,ite_false,
    ite_true,e,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem kept {h : ℝ} (e : d.right h) : (d.split u p q).right h := by
  intro i hi
  have b := e i hi
  unfold read at b ⊢
  rw [split_value _ _ _ _ _ (fun w => w.read i) (fun _ => promoted_read _ _ _)]
  linarith

def allowed (w : Draw) := w.dim = 2 ∨ w.dim = 4 ∨ 6 ≤ w.dim

theorem shape (a : ∀ j, allowed (d.draw j)) :
    ∀ j, allowed ((d.split (by decide : 2 ≤ 4) p q).draw j) := by
  intro j
  have b := a j.1
  unfold allowed at b ⊢
  simp only [split]
  split
  · rw [promoted_dim]; split <;> omega
  · exact b

theorem after2 (a : ∀ j, allowed (d.draw j)) :
    (d.split (by decide : 2 ≤ 4) p q).cost 4 = (1-t)*d.cost 4+t ∧
    (d.split (by decide : 2 ≤ 4) p q).cost 6 = d.cost 6 := by
  have e (j : d.Index) : event 4 (promote 2 (d.draw j)) = 1 := by
    have b := a j
    unfold allowed at b
    unfold event
    rw [promoted_dim,ite_eq_left (by split <;> omega)]
  have g (j : d.Index) : event 6 (promote 2 (d.draw j)) = event 6 (d.draw j) := by
    simp only [event,promoted_dim]
    split_ifs <;> first | rfl | omega
  have c : d.expect (fun _ => 1) = 1 := by simp [expect,d.total]
  unfold cost
  rw [split_value _ _ _ _ _ (fun _ => 1) e,c,split_value _ _ _ _ _ (event 6) g]
  constructor <;> ring

theorem after4 (a : ∀ j, allowed (d.draw j)) :
    (d.split (by decide : 4 ≤ 4) p q).cost 4 = d.cost 4 ∧
    (d.split (by decide : 4 ≤ 4) p q).cost 6 = (1-t)*d.cost 6+t*d.cost 4 := by
  have e (j : d.Index) : event 4 (promote 4 (d.draw j)) = event 4 (d.draw j) := by
    simp only [event,promoted_dim]
    split_ifs <;> first | rfl | omega
  have g (j : d.Index) : event 6 (promote 4 (d.draw j)) = event 4 (d.draw j) := by
    have b := a j
    unfold allowed at b
    simp only [event,promoted_dim]
    split_ifs <;> first | rfl | omega
  unfold cost
  rw [split_value _ _ _ _ _ (event 4) e,split_value _ _ _ _ _ (event 4) g]
  exact ⟨by ring,rfl⟩

end FlagResolution.Window.Deck
