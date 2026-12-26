module

public import SmithLayers.Maximum

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

open Finset
variable {A B D E F : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {M : Matrix E B ℤ} {N : Matrix F D ℤ} {q : D → ℤ}

/-- The original simultaneous equations, prior to any reduction. -/
abbrev Solutions (M : Matrix E B ℤ) (G : Type) [AddCommGroup G] :=
  {x : B → G // act M x = 0}

abbrev Killed (G : Type) [AddCommGroup G] (b : ℤ) := {x : G // b • x = 0}
def killed (G : Type) [AddCommGroup G] (b : ℤ) := Nat.card (Killed G b)

theorem Reform.matches (a : Reform M N) (G : Type) [AddCommGroup G] :
    Nonempty (Solutions M G ≃ Solutions N G) := by
  obtain ⟨V,W,X,Y,v,w,l,r⟩ := a
  let f : (B → G) ≃ (D → G) :=
    ⟨act W, act V, fun x => by rw [compose,v,identity],fun x => by rw [compose,w,identity]⟩
  refine ⟨Equiv.subtypeEquiv f ?_⟩
  intro x
  change act M x = 0 ↔ act N (act W x) = 0
  constructor
  · intro e
    rw [← l, ← compose, ← compose,compose V W,v,identity,e,act_zero]
  intro t
  have e := congrArg (act Y) t
  rw [compose Y,r, ← compose, compose V W,v,identity,act_zero] at e
  exact e

def diagonal_solutions (q : D → ℤ) (G : Type) [AddCommGroup G] :
    Solutions (Matrix.diagonal q) G ≃ ∀ i, Killed G (q i) := by
  refine Equiv.trans ?_ Equiv.subtypePiEquivPi
  apply Equiv.subtypeEquivRight
  intro x
  rw [diagonal,funext_iff]
  rfl

theorem solution_count (a : Smith M q) (G : Type) [AddCommGroup G] :
    Nat.card (Solutions M G) = ∏ i, killed G (q i) := by
  obtain ⟨f⟩ := a.1.reform.matches G
  rw [Nat.card_congr (f.trans (diagonal_solutions q G)),Nat.card_pi]
  rfl

theorem killed_zero (G : Type) [AddCommGroup G] : killed G 0 = Nat.card G := by
  refine Nat.card_congr ⟨Subtype.val,fun x => ⟨x,zero_smul _ _⟩,fun _ => rfl,fun _ => rfl⟩

theorem killed_one (G : Type) [AddCommGroup G] : killed G 1 = 1 := by
  simp [killed,Killed]

theorem killed_mod (m : ℕ) [NeZero m] (b : ℤ) :
    killed (ZMod m) b = m.gcd b.natAbs := by
  have e : ∀ x : ZMod m, b • x = 0 ↔ x ∈ (nsmulAddMonoidHom b.natAbs).ker := by
    intro x
    change _ ↔ b.natAbs • x = 0
    cases b <;> simp
    rw [add_comm (-1),← neg_add,neg_mul,neg_eq_zero]
  rw [killed,Nat.card_congr (Equiv.subtypeEquivRight e)]
  have z := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod m) b.natAbs
  rw [Nat.card_eq_fintype_card (α := ZMod m),ZMod.card] at z
  exact z

theorem prime_gcd (p : Nat.Primes) (n : ℕ) (b : ℤ) :
    (p.val^n).gcd b.natAbs =
      p.val ^ (if b = 0 then n else min n (padicValInt p.val b)) := by
  by_cases e : b = 0
  · simp [e]
  rw [ite_eq_right e,value_eq]
  obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow p.2).mp (Nat.gcd_dvd_left (p.val^n) b.natAbs)
  have t := congrArg (fun a => Nat.factorization a p.val) h
  rw [Nat.factorization_gcd (pow_ne_zero _ p.2.ne_zero) (Int.natAbs_ne_zero.mpr e),
    Finsupp.inf_apply,Nat.factorization_pow_self p.2,Nat.factorization_pow_self p.2] at t
  exact h.trans (congrArg (p.val ^ ·) t.symm)

theorem modular_count (a : Smith M q) (p : Nat.Primes) (n : ℕ) :
    Nat.card (Solutions M (ZMod (p.val^n))) = p.val ^ Measure.spectrum p q n := by
  have : NeZero (p.val^n) := ⟨pow_ne_zero n p.2.ne_zero⟩
  rw [solution_count a, Measure.spectrum]
  simp_rw [killed_mod,prime_gcd]
  exact prod_pow_eq_pow_sum _ _ _



def asHom (M : Matrix E B ℤ) (G : Type) [AddCommGroup G] : (B → G) →+ (E → G) where
  toFun := act M
  map_zero' := act_zero M
  map_add' x y := by funext i; simp [act,smul_add,sum_add_distrib]

abbrev Output (M : Matrix E B ℤ) (G : Type) [AddCommGroup G] :=
  (E → G) ⧸ (asHom M G).range

omit [DecidableEq B] in
theorem card_balance (M : Matrix E B ℤ) (G : Type) [AddCommGroup G] :
    Nat.card (Output M G) * Nat.card G ^ Fintype.card B =
      Nat.card (Solutions M G) * Nat.card G ^ Fintype.card E := by
  have a := (asHom M G).ker.card_mul_index
  have b := (asHom M G).range.card_mul_index
  rw [AddSubgroup.index_ker,Nat.card_fun,Nat.card_eq_fintype_card (α := B)] at a
  rw [AddSubgroup.index_eq_card,Nat.card_fun,Nat.card_eq_fintype_card (α := E)] at b
  rw [← a, ← b]
  change Nat.card (Output M G) * (Nat.card (Solutions M G) * _) =
    Nat.card (Solutions M G) * (_ * Nat.card (Output M G))
  ring

theorem output_count (M : Matrix E B ℤ) (p : Nat.Primes) (n : ℕ) (a : Smith M q) {d : ℕ}
    (shape : Fintype.card E = Fintype.card B + d) :
    Nat.card (Output M (ZMod (p.val^n))) = p.val ^ (d*n + Measure.spectrum p q n) := by
  have : NeZero (p.val^n) := ⟨pow_ne_zero n p.2.ne_zero⟩
  have t := card_balance M (ZMod (p.val^n))
  rw [modular_count a, Nat.card_eq_fintype_card (α := ZMod (p.val^n)),ZMod.card,shape,
    pow_add,← mul_assoc,mul_right_comm] at t
  rw [pow_add,mul_comm d n,pow_mul,mul_comm]
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos p.2.pos n) (Fintype.card B))
  exact t

omit [DecidableEq D] in
theorem pad_count (P U : Type) [Fintype P] [Fintype U] (G : Type) [AddCommGroup G]
    (q : D → ℤ) :
    ∏ i, killed G (padded P U q i) = Nat.card G ^ Fintype.card U * ∏ i, killed G (q i) := by
  simp only [Fintype.prod_sum_type,padded,Sum.elim_inl,Sum.elim_inr,killed_one,killed_zero,
    prod_const_one,one_mul, prod_const,card_univ]


end SmithLayers.Integral
