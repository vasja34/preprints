module

public import SmithEntropy.Fixed

@[expose] public section
noncomputable section

/-! The index n is a bound on all paths. At an internal node only the reply at the displayed address selects a child. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}

inductive Tree : ℕ → Type where
  | returnProfile {n : ℕ} (y : Profile) : Tree n
  | ask {n : ℕ} (q : Query) (branch : ℕ → Tree n) : Tree (n+1)

namespace Tree
variable {n : ℕ}

def run : {n : ℕ} → Tree n → Profile → Profile
  | _, .returnProfile y, _ => y
  | _, .ask q f, x => run (f (x q)) x

def path : {n : ℕ} → Tree n → Profile → Finset Query
  | _, .returnProfile _, _ => ∅
  | _, .ask q f, x => insert q (path (f (x q)) x)

theorem path_le (t : Tree n) (x : Profile) : (t.path x).card ≤ n := by
  induction t with
  | returnProfile => simp [path]
  | ask q f ih => exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

theorem replay (t : Tree n) (same : ∀ q ∈ t.path x, x q = y q) : t.run x = t.run y := by
  induction t with
  | returnProfile => rfl
  | ask q f ih =>
    rw [path] at same
    rw [run,run,← same q (mem_insert_self ..)]
    exact ih _ (fun _ h => same _ (mem_insert_of_mem h))

def translate (a : Query → Query) (b : Profile → Profile) :
    {n : ℕ} → Tree n → Tree n
  | _, .returnProfile y => .returnProfile (b y)
  | _, .ask q f => .ask (a q) (fun i => translate a b (f i))

theorem translation (t : Tree n) (a : Query → Query) (b : Profile → Profile) (x : Profile) :
    (t.translate a b).run x = b (t.run (x ∘ a)) := by
  induction t with
  | returnProfile => rfl
  | ask q f ih =>
    rw [translate,run,run];exact ih _

def recovers (B r : ℕ) (t : Tree n) := ∀ x, Valid B r x → t.run x = x

theorem all_first {t : Tree n} (h : t.recovers B r) (hr : 0 < r) {p : Prime} (hp : p ∈ primes B) :
    (p,0) ∈ t.path 0 := by
  rw [mem_primes] at hp
  by_contra ne
  have a : Valid B r (declared p 1) := cyclic (by simpa using hp) hr
  have b := trivial_case (p.property.pos.trans_le hp) r
  have eq : t.run 0 = t.run (declared p 1) := by
    apply t.replay
    intro q k
    have z : q ≠ (p,0) := by rintro rfl; contradiction
    simpa [show declared p 0 = 0 by ext; simp [declared]] using differ_at z
  rw [h _ b, h _ a] at eq
  simpa [declared] using congrFun eq (p,0)

theorem lower {t : Tree n} (h : t.recovers B r) (hr : 0 < r) : Nat.primeCounting B ≤ n := by
  let a : Prime → Query := fun p => (p,0)
  have f : Injective a := fun _ _ e => congrArg Prod.fst e
  have sub : (primes B).image a ⊆ t.path 0 := image_subset_iff.mpr (fun _ hp => all_first h hr hp)
  rw [←primes_size,←card_image_of_injective _ f]
  exact (card_le_card sub).trans (t.path_le 0)

end Tree
end SmithEntropy.Layers
