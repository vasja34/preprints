module

public import History.Scale

@[expose] public section

/-! Deterministic adaptive queries and arbitrary errors per reply.
A chooser can be evaluated on a completed transcript, but may inspect
only earlier entries. A fixed point lemma supplies actual transcripts. -/
namespace History
noncomputable section
variable {m n h : ℕ} {p e : ℝ}

def priorOnly (ask : (Fin m → ℝ) → Fin m → Query n h) : Prop :=
  ∀ a b t, (∀ s, s < t → a s = b s) → ask a t = ask b t

theorem transcript (ask : (Fin m → ℝ) → Fin m → Query n h) (validPlan : priorOnly ask)
    (reply : Query n h → ℝ) :
    ∃ z, ∀ t, z t = reply (ask z t) := by
  have aux (k : ℕ) (hk : k ≤ m) :
      ∃ z, ∀ t : Fin m, t.val < k → z t = reply (ask z t) := by
    induction k with
    | zero => exact ⟨fun _ => 0,fun t ht => by omega⟩
    | succ k ih =>
      obtain ⟨z,eq⟩ := ih (by omega)
      let t : Fin m := ⟨k,hk⟩
      let z' := fun s : Fin m => if s = t then reply (ask z s) else z s
      refine ⟨z', ?_⟩
      intro s hs
      have prev : ask z' s = ask z s := by
        apply validPlan
        intro i hi
        have ne : i ≠ t := by intro e; subst i; exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hs)) hi
        simp [z', ne]
      rw [prev]
      by_cases same : s = t
      · simp [z',same]
      · have less : s.val < k := by
          have neq : s.val ≠ k := fun he => same (Fin.ext he)
          omega
        simpa [z',same] using eq s less
  obtain ⟨z,eq⟩ := aux m le_rfl
  exact ⟨z,fun t => eq t t.isLt⟩

def locatable (p e : ℝ) (h n m : ℕ) : Prop :=
  ∃ (ask : (Fin m → ℝ) → Fin m → Query n h) (decode : (Fin m → ℝ) → Fin n),
    priorOnly ask ∧
    ∀ {E : Type} [Lattice E] [OrderTop E] {d : Measure E} (S : Baseline d)
      (T : Pair d p) (b : Fin n) (z : Fin m → ℝ),
      (∀ t, |z t - response S T (ask z t) b| ≤ e) → decode z = b

def fixedSearch {E : Type} [Lattice E] [OrderTop E] {d : Measure E}
    (S : Baseline d) (T : Pair d p) (e : ℝ) (h n m : ℕ) : Prop :=
  ∃ (ask : (Fin m → ℝ) → Fin m → Query n h) (decode : (Fin m → ℝ) → Fin n),
    priorOnly ask ∧ ∀ (b : Fin n) (z : Fin m → ℝ),
      (∀ t, |z t - response S T (ask z t) b| ≤ e) → decode z = b

theorem witness_budget {E : Type} [Lattice E] [OrderTop E] {d : Measure E}
    (S : Baseline d) (T : Pair d p) (low : triple S.B.cuts = 1/6)
    (high : triple T.B.cuts = extremum p) (he : 0 ≤ e)
    (hh : 2 ≤ h) (many : 2 ≤ n) (possible : fixedSearch S T e h n m) :
    n ≤ 2^m ∧ 2*e < 1/24 - residualCap p := by
  obtain ⟨ask,decode,ok,right⟩ := possible
  constructor
  · have zFor (b : Fin n) := transcript ask ok (fun q => response S T q b)
    choose z correct using zFor
    let plan := fun b => ask (z b)
    have same (b : Fin n) : trace S T plan b = z b := funext fun t => (correct b t).symm
    apply budget_lower S T plan
    · intro b c t eq
      simp only [same] at eq
      exact ok _ _ _ eq
    · have dec (b : Fin n) : decode (z b) = b := by
        apply right
        exact fun t => by rw [correct b t, sub_self, abs_zero]; exact he
      intro b c eq
      rw [same b,same c] at eq
      exact (dec b).symm.trans ((congrArg decode eq).trans (dec c))
  · by_contra! bad
    have over : margin p ≤ 2*e := max_le (by linarith) bad
    obtain ⟨reply, common⟩ := common_masks (n := n) S T low high hh
    obtain ⟨z,hz⟩ := transcript ask ok reply
    have dec (b : Fin n) : decode z = b := by
      apply right
      intro t
      rw [hz t]
      exact (common b _).trans (by linarith)
    have zero := dec ⟨0,by omega⟩
    have one := dec ⟨1,many⟩
    exact Nat.zero_ne_one (congrArg Fin.val (zero.symm.trans one))

theorem strategy_lower (hp : 0 < p) (half : p ≤ 1/2) (he : 0 ≤ e)
    (hh : 2 ≤ h) (many : 2 ≤ n) (possible : locatable p e h n m) :
    n ≤ 2^m ∧ 2*e < 1/24 - residualCap p := by
  obtain ⟨_,S,T,_,low,high,_⟩ := least_gap hp half
  obtain ⟨ask,decode,ok,right⟩ := possible
  exact witness_budget S T low high he hh many ⟨ask,decode,ok,right S T⟩

def knownSum (h n : ℕ) (p : ℝ) (mask : Fin n → Bool) :=
  let r : ℝ := (Finset.univ.filter (fun i => mask i = true)).card
  r * ((h:ℝ)/2 - p^3) + (n-r) * ((h:ℝ)/2 - 1/8)

theorem strategy_upper (hh : 2 ≤ h) (hn : 0 < n) (bound : n ≤ 2^m)
    (gap : 2*e < 1/24 - residualCap p) : locatable p e h n m := by
  classical
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin m → Bool) := by
    simpa [Fintype.card_fun] using bound
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hcard
  let mask := fun t b => code b t
  let bits := fun z : Fin m → ℝ => fun t =>
    decide (knownSum h n p (mask t) - z t < maskMiddle p)
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨fun _ t => test hh (mask t), fun z => Function.invFun code (bits z), ?_, ?_⟩
  · exact fun _ _ _ _ => rfl
  intro E _ _ d S T b z err
  have exactBits : bits z = code b := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [bits,decide_eq_true_eq]
    have count : knownSum h n p (mask t) = reference S T (test hh (mask t)) :=
      (reference_count S T hh (mask t)).symm
    rw [count]
    exact (membership S T hh (mask t) b (z t) ((err t).trans_lt (by linarith))).1
  change Function.invFun code (bits z) = b
  rw [exactBits]
  exact Function.leftInverse_invFun code.injective b

theorem search_iff (hp : 0 < p) (half : p ≤ 1/2) (he : 0 ≤ e)
    (hh : 2 ≤ h) (many : 2 ≤ n) :
    locatable p e h n m ↔ n ≤ 2^m ∧ 2*e < 1/24 - residualCap p :=
  ⟨strategy_lower hp half he hh many, fun ok => strategy_upper hh (by omega) ok.1 ok.2⟩

theorem singleton (p e : ℝ) (hh : 2 ≤ h) : locatable p e h 1 0 :=
  ⟨fun _ _ => test hh (fun _ => false), fun _ => 0, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => Subsingleton.elim _ _⟩

end
end History
