module

public import FourChannels.Classification

@[expose] public section
noncomputable section

/-! Exact scalar access. Only channels already promised to pass are decoded. -/

namespace FourChannels
open Kind

variable {D : Type} [Fintype D] [DecidableEq D]

def decideKind (a b c : ℂ) : Kind :=
  if a = 1 then (if b = 1 then identity else dephase)
  else (if c = 0 then mixed else uniform)

def probes (z w : D) (T : Table D) : ℂ × ℂ × ℂ :=
  (T (.const z), T ⟨z,w,z,w⟩, T ⟨z,w,z,z⟩)

/-- Query a repeated symbol, then a single address depending on its answer. -/
def follow (z w : D) (T : Table D) : Kind :=
  if T (.const z) = 1 then
    if T ⟨z,w,z,w⟩ = 1 then identity else dephase
  else
    if T ⟨z,w,z,z⟩ = 0 then mixed else uniform

omit [Fintype D] [DecidableEq D] in
theorem follow_probes (z w : D) (T : Table D) :
    follow z w T = decideKind (probes z w T).1 (probes z w T).2.1 (probes z w T).2.2 := rfl

theorem read_standard {z w : D} (hz : z ≠ w) (e : Kind) :
    follow z w (standard D e) = e := by
  let : Nontrivial D := ⟨⟨z,w,hz⟩⟩
  have h : (Fintype.card D : ℂ) ≠ 1 :=
    Nat.cast_ne_one.mpr (ne_of_gt Fintype.one_lt_card)
  have h₀ : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases e <;> simp [follow,standard,Quad.const,Quad.diag,hz,h,h₀]

theorem three_probes {z w : D} (hz : z ≠ w) :
    Function.Injective (fun e => probes z w (standard D e)) := by
  intro e f h
  rw [← read_standard hz e,← read_standard hz f,follow_probes,follow_probes]
  simp only at h
  rw [h]

theorem four_distinct [Nontrivial D] : Function.Injective (standard D) := by
  obtain ⟨z,w,hn⟩ := exists_pair_ne D
  exact fun _ _ h => three_probes hn (congrArg (probes z w) h)

theorem kind_count : Fintype.card Kind = 4 := by decide

/-- A distinguishing pair would have to allocate one entry to each of two
disjoint tasks. Both such entries ignore the same remaining pair. -/
theorem no_pair (x y : Quad D) :
    ¬ Function.Injective (fun e => (standard D e x, standard D e y)) := by
  intro h
  let A := standard D identity
  let B := standard D dephase
  let C := standard D mixed
  let F := standard D uniform
  have ab (u : Quad D) (e : A u ≠ B u) : B u = C u ∧ C u = F u := by
    simp only [A,B,C,F,standard] at *
    split_ifs at * <;> grind
  have cf (u : Quad D) (e : C u ≠ F u) : B u = C u := by
    simp only [B,C,F,standard] at *
    split_ifs at * <;> grind
  have ne₁ : ¬(A x = B x ∧ A y = B y) := fun v =>
    (by decide : identity ≠ dephase) (h (Prod.ext v.1 v.2))
  have ne₂ : ¬(C x = F x ∧ C y = F y) := fun v =>
    (by decide : mixed ≠ uniform) (h (Prod.ext v.1 v.2))
  have ne₃ : ¬(B x = C x ∧ B y = C y) := fun v =>
    (by decide : dephase ≠ mixed) (h (Prod.ext v.1 v.2))
  by_cases hx : A x = B x
  · have yv := ab y (fun v => ne₁ ⟨hx,v⟩)
    exact ne₃ ⟨cf x (fun e => ne₂ ⟨e,yv.2⟩),yv.1⟩
  · have xv := ab x hx
    exact ne₃ ⟨xv.1,cf y (fun e => ne₂ ⟨xv.2,e⟩)⟩

theorem no_single (x : Quad D) : ¬ Function.Injective (fun e => standard D e x) :=
  fun h => no_pair x x (fun _ _ e => h (congrArg Prod.fst e))

theorem decode {d : ℕ} [NeZero d] (hd : 2 ≤ d) {T : Table (Fin d)} (h : Channel T)
    (p : Passes T) {z w : Fin d} (hz : z ≠ w) :
    T = standard (Fin d) (follow z w T) ∧
      ∀ e, T = standard (Fin d) e → e = follow z w T := by
  obtain ⟨e,he⟩ := (cyclic_iff_four hd h).mp p
  exact ⟨by rw [he,read_standard hz],fun f hf => by rw [hf,read_standard hz]⟩

end FourChannels
