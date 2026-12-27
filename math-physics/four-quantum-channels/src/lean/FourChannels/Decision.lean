module

public import FourChannels.Perturbation

@[expose] public section
noncomputable section

/-! A deterministic observer chooses the next address or stops on the basis
of previous answers. The history determines all previous choices. Runs only
need to terminate on the promised class. The log retains duplicate reads. -/

namespace FourChannels
open Kind

variable {D : Type}

abbrev Policy (D : Type) := List ℂ → Bool ⊕ Quad D

inductive Run (P : Policy D) (T : Table D) : List ℂ → List (Quad D) → Bool → Prop
  | halt {a b} (h : P a = .inl b) : Run P T a [] b
  | ask {a x q b} (h : P a = .inr x) (r : Run P T (a ++ [T x]) q b) :
      Run P T a (x :: q) b

variable {P : Policy D} {T U : Table D} {a : List ℂ} {q : List (Quad D)} {b : Bool}

theorem Run.unique (r : Run P T a q b) {v : List (Quad D)} {c : Bool}
    (s : Run P T a v c) : q = v ∧ b = c := by
  induction r generalizing v c with
  | halt h => cases s with
    | halt g => exact ⟨rfl, Sum.inl.inj (h.symm.trans g)⟩
    | ask g _ => simp [h] at g
  | ask h _ ih => cases s with
    | halt g => simp [h] at g
    | ask g u =>
      obtain rfl := Sum.inr.inj (h.symm.trans g)
      obtain ⟨rfl,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩

theorem Run.transfer (r : Run P T a q b) (h : ∀ x ∈ q, U x = T x) : Run P U a q b := by
  induction r with
  | halt e => exact .halt e
  | @ask a x q b e _ ih =>
    apply Run.ask e
    rw [h x (by simp)]
    exact ih fun v hv => h v (by simp [hv])

def fixed (xs : List (Quad D)) (judge : List ℂ → Bool) : Policy D :=
  fun ans => if h : ans.length < xs.length then .inr xs[ans.length]
    else .inl (judge ans)

theorem fixed_run (xs : List (Quad D)) (judge : List ℂ → Bool) (T : Table D) :
    Run (fixed xs judge) T [] xs (judge (xs.map T)) := by
  suffices ∀ p q, Run (fixed (p++q) judge) T (p.map T) q (judge ((p++q).map T)) by
    simpa using this [] xs
  intro p q
  induction q generalizing p with
  | nil => apply Run.halt; simp [fixed]
  | cons x q ih =>
    apply Run.ask (x := x)
    · simp [fixed]
    · simpa using ih (p++[x])

section
variable [Fintype D] [LinearOrder D]

def Solves (P : Policy D) (F : Set (Table D)) : Prop :=
  ∀ T, Channel T → ∃ q b, Run P T [] q b ∧ (b = true ↔ T ∈ F)

/-- The same argument handles every finite list containing the mixed replacement. -/
theorem adaptive_lower [Nonempty D] {F : Set (Table D)} (hf : F.Finite)
    (hm : standard D mixed ∈ F) (hp : Solves P F)
    (r : Run P (standard D mixed) [] q b) :
    Fintype.card D ^ 4 ≤ 2*q.length + Fintype.card D := by
  obtain ⟨_,_,s,h⟩ := hp _ (standard_channel mixed)
  have hb : b = true := (r.unique s).2.trans (h.mpr hm)
  by_contra! hn
  have hq : 2*q.toFinset.card + Fintype.card D < Fintype.card D ^ 4 := by
    have l := List.toFinset_card_le q
    omega
  obtain ⟨S,hs,no,obs⟩ := ambiguity q.toFinset hq F hf
  have twin := r.transfer (U := S) fun x hx => obs x (List.mem_toFinset.mpr hx)
  obtain ⟨_,_,s',h'⟩ := hp S hs
  exact no (h'.mp ((s'.unique twin).2.trans hb))

open scoped Classical in
def compareStandards (z : D) (ans : List ℂ) : Bool :=
  decide (∃ e, ans = (addresses z).toList.map (standard D e))

def verifier (z : D) := fixed (addresses z).toList (compareStandards z)

theorem fixed_decides (z : D) (h : Channel T) :
    compareStandards z ((addresses z).toList.map T) = true ↔ Listed T := by
  let : Nonempty D := ⟨z⟩
  simp only [compareStandards, decide_eq_true_eq,List.map_eq_map_iff,Finset.mem_toList]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e,complete_addresses z h (standard_channel _) he⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e,fun _ _ => rfl⟩

theorem fixed_upper (z : D) :
    Solves (verifier z) (Set.range (standard D)) ∧
      ∀ T q b, Run (verifier z) T [] q b →
        2*q.length + Fintype.card D = Fintype.card D ^ 4 := by
  constructor
  · intro T ht
    refine ⟨_,_,fixed_run (addresses z).toList (compareStandards z) T,?_⟩
    rw [fixed_decides z ht]
    exact ⟨fun ⟨e,h⟩ => ⟨e,h.symm⟩,fun ⟨e,h⟩ => ⟨e,h.symm⟩⟩
  · intro T xs v r
    have e := (r.unique (fixed_run _ _ T)).1
    rw [e,Finset.length_toList,count_addresses]

theorem verification_optimal [Nonempty D] (z : D) :
    (Solves (verifier z) (Set.range (standard D)) ∧
      ∀ T q b, Run (verifier z) T [] q b →
        2*q.length + Fintype.card D = Fintype.card D ^ 4) ∧
    ∀ S, Solves S (Set.range (standard D)) →
      ∃ xs, Run S (standard D mixed) [] xs true ∧
        Fintype.card D ^ 4 ≤ 2*xs.length + Fintype.card D := by
  refine ⟨fixed_upper z,fun S h => ?_⟩
  obtain ⟨xs,v,r,hv⟩ := h _ (standard_channel mixed)
  have hm : standard D mixed ∈ Set.range (standard D) := ⟨_,rfl⟩
  obtain rfl := hv.mpr hm
  exact ⟨xs,r,adaptive_lower (Set.finite_range _) hm h r⟩

end
end FourChannels
