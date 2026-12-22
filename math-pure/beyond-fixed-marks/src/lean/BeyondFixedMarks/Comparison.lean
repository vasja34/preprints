module

public import BeyondFixedMarks.Covers

@[expose] public section

noncomputable section
namespace BeyondFixedMarks
open ArithmeticProofFramework RankComparison

def Transfer (b : Bool) (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (B : ArithmeticGaussianGeometry) (q : Nat.Primes) : Prop :=
  ∀ (x : Unary) (c : ℚ), 0 < c → c < 1 →
    Shadow A p (chain x (schedule c b)) → Shadow B q (chain x (schedule c b))

variable {A B : ArithmeticGaussianGeometry} {p q : Nat.Primes} {b : Bool}

theorem unary_order (h : Transfer b A p B q) (x : Unary) : num A x ≤ num B x := by
  by_contra! g
  obtain ⟨c,l,u⟩ := exists_rat_btwn g
  have hc := (box B x).1.trans_lt l
  have lt := u.trans_le (box A x).2
  have t := h x c (by exact_mod_cast hc) (by exact_mod_cast lt)
  rw [exact_cut _ _ _ hc lt,exact_cut _ _ _ hc lt] at t
  split at t
  · exact l.not_gt (t u)
  · exact l.not_ge (t u.le)

theorem refine_of_unary (h : ∀ x : Unary, num A x ≤ num B x) : Refines A B := by
  intro u hu
  have yes : Covers A (sums u) := by rw [Covers,sums_join]; exact hu
  rw [gap _ _ (sums_mono A u)] at yes
  suffices Covers B (sums u) by rwa [Covers,sums_join] at this
  rw [gap _ _ (sums_mono B u)]
  rintro ⟨d,hd,k⟩
  exact yes ⟨d,hd,fun n => (k n).trans (sub_le_sub_left (h (sums u n)) _)⟩

theorem transfer_iff (b : Bool) (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (B : ArithmeticGaussianGeometry) (q : Nat.Primes) :
    Transfer b A p B q ↔ Refines A B := by
  constructor
  · exact fun h => refine_of_unary (unary_order h)
  · intro h x c _ _
    rw [shadow,shadow]
    exact h _

theorem compare (b : Bool) (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (B : ArithmeticGaussianGeometry) (q : Nat.Primes) :
    Transfer b A p B q ↔ ∃! f, Geometric A B f := by
  rw [transfer_iff,classification]

theorem transport (h : Transfer b A p B q) (s t : Nat.Primes) (u : ℕ → Unary) :
    Shadow A s u ↔ Shadow B t u := by
  have r := (transfer_iff _ _ _ _ _).mp h
  have back : Profiles B A := fun {_} _ e => (profile r e).symm
  rw [shadow,shadow]
  exact ⟨r u,RankComparison.natural (geometric back) u⟩

/-- The alternative label contains an exhibited support for each cut. -/
structure Located where
  path : PartitionPath MixedAlphabetIndex
  height : ℝ
  region : Sites
  valid : path.IsFiltrationOn region

def Located.erase (a : Located) : Label :=
  (⟨a.path,a.region,a.valid⟩,a.height)

def locate (a : Label) : Located :=
  ⟨a.1.val,a.2,a.1.property.choose,a.1.property.choose_spec⟩

theorem erase_locate (a : Label) : (locate a).erase = a := rfl

abbrev Written (i : Type) [Fintype i] := SubmoduleEval ℚ Located i
variable {i : Type} [Fintype i]

def relabel {C D : Type} (g : C → D) :
    {i : Type} → [Fintype i] → SubmoduleEval ℚ C i → SubmoduleEval ℚ D i
  | _, _, .gen a => .gen (g a)
  | _, _, @SubmoduleEval.bot _ _ _ k inst => @SubmoduleEval.bot _ _ _ k inst
  | _, _, @SubmoduleEval.sup _ _ _ _ _ x y => .sup (relabel g x) (relabel g y)
  | _, _, @SubmoduleEval.inf _ _ _ _ _ x y => .inf (relabel g x) (relabel g y)
  | _, _, @SubmoduleEval.map _ _ _ _ _ _ _ t x => .map t (relabel g x)
  | _, _, @SubmoduleEval.comap _ _ _ _ _ _ _ t x => .comap t (relabel g x)

theorem round_trip (x : Form i) : relabel Located.erase (relabel locate x) = x := by
  induction x <;> simp_all only [relabel,erase_locate]

theorem erase_ev (A : ArithmeticGaussianGeometry) (x : Written i) :
    ev A (relabel Located.erase x) =
    SubmoduleEval.eval (M := A.M.toSubmoduleSystem) (cuts A ∘ Located.erase) x := by
  induction x <;> simp_all only [ev,relabel,SubmoduleEval.eval,Function.comp_apply]

def entered (u : ℕ → Written Unit) (n : ℕ) : Unary := relabel Located.erase (u n)

theorem written_bridge (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (u : ℕ → Written Unit) :
    Sees A p (entered u) ↔
    (⨆ s : Finset ℕ, A.red p (s.sup fun n => SubmoduleEval.eval (M := A.M.toSubmoduleSystem)
      (cuts A ∘ Located.erase) (u n))) = ⊤ := by
  rw [syntax_bridge,Shadow]
  simp only [entered,erase_ev]

end BeyondFixedMarks
