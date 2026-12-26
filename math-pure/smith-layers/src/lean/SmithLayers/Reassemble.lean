module

public import SmithLayers.PinProfile

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open Finset
variable {I : Type} [Fintype I] {r d : ℕ}

theorem origin (d : ℕ) (e : I → ℕ) : mass d e univ 0 = 0 := by simp [mass]

theorem stop (d : ℕ) (e : I → ℕ) (k : ℕ) :
    mass d e univ (k+1) = mass d e univ k + d ↔ ∀ i, e i ≤ k := by
  rw [increment]
  simp [card_eq_zero,filter_eq_empty_iff]

theorem completion (d : ℕ) (e : I → ℕ) :
    ∃ k, mass d e univ (k+1) = mass d e univ k + d :=
  ⟨univ.sup e,(stop _ _ _).mpr fun i => le_sup (f:=e) (mem_univ i)⟩

theorem stalled (d k : ℕ) :
    (∀ j ≤ k, mass d (fun _ : Unit => k+1) univ j =
      mass (d+1) (fun _ : Unit => 0) univ j) ∧
    mass d (fun _ : Unit => k+1) univ (k+2) ≠ mass (d+1) (fun _ : Unit => 0) univ (k+2) := by
  simp [mass,add_mul]
  omega

theorem sorted_threshold {e : Fin r → ℕ} (h : Monotone e) (i : Fin r) (j : ℕ) :
    j < e i ↔ r ≤ i.val + (univ.filter (fun a => j < e a)).card := by
  constructor
  · intro v
    have b : Ici i ⊆ univ.filter (fun a => j < e a) := by
      intro a k
      exact mem_filter.mpr ⟨mem_univ _,v.trans_le (h (mem_Ici.mp k))⟩
    have := card_le_card b
    rw [Fin.card_Ici] at this
    omega
  intro v
  by_contra p
  have b : univ.filter (fun a => j < e a) ⊆ Ioi i := by
    intro a k
    exact mem_Ioi.mpr (lt_of_not_ge fun z => p ((mem_filter.mp k).2.trans_le (h z)))
  have := card_le_card b
  rw [Fin.card_Ioi] at this
  omega

/-- Count positive thresholds that reach position i in a left-padded list. -/
def decode {r : ℕ} (i : Fin r) (d k : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((range k).filter fun j => r + f j + d ≤ i.val + f (j+1)).card

theorem local_recovery {e : Fin r → ℕ} (h : Monotone e) {k : ℕ}
    (s : mass d e univ (k+1) = mass d e univ k + d) (i : Fin r) :
    decode i d k (mass d e univ) = e i := by
  unfold decode
  have l := (stop d e k).mp s i
  rw [show ((range k).filter fun j =>
      r+mass d e univ j+d ≤ i.val+mass d e univ (j+1)) = range (e i) from ?_, card_range]
  ext j
  rw [mem_filter,mem_range,mem_range,increment]
  have := sorted_threshold h i j
  omega

def recoverPrime (i : Fin r) (d : ℕ) (k : Nat.Primes → ℕ)
    (f : Nat.Primes → ℕ → ℕ) (b : ℕ) :=
  if h : b.Prime then decode i d (k ⟨b,h⟩) (f ⟨b,h⟩) else 0

theorem global_recovery {q : Fin r → ℕ} (h : ∀ i, q i ≠ 0)
    (s : ∀ i j, i ≤ j → q i ∣ q j) (P : Finset ℕ)
    (cover : ∀ i, (q i).primeFactors ⊆ P) (k : Nat.Primes → ℕ)
    (f : Nat.Primes → ℕ → ℕ) (spec : ∀ p, f p = mass d (exps q p) univ)
    (done : ∀ p : Nat.Primes, p.val ∈ P → f p (k p+1) = f p (k p)+d) (i : Fin r) :
    (∏ b ∈ P, b ^ recoverPrime i d k f b) = q i := by
  have e (b) (m : b ∈ P) : recoverPrime i d k f b = (q i).factorization b := by
    unfold recoverPrime
    split
    · rename_i hb
      let p : Nat.Primes := ⟨b,hb⟩
      have a := done p m
      rw [spec p] at a
      change decode i d (k p) (f p) = exps q p i
      rw [spec p]
      have l : Monotone (exps q p) :=
        fun x y xy => (Nat.factorization_le_iff_dvd (h x) (h y)).mpr (s x y xy) p.val
      exact local_recovery l a i
    · exact (Nat.factorization_eq_zero_of_not_prime _ (by assumption)).symm
  have v := Nat.prod_factorization_pow_eq_self (h i)
  unfold Finsupp.prod at v
  refine (prod_congr rfl (fun b m => congrArg (b ^ ·) (e b m))).trans
    ((prod_subset (show (q i).factorization.support ⊆ P by rw [Nat.support_factorization];exact cover i)
      ?_).symm.trans v)
  intro b _ n
  rw [Finsupp.notMem_support_iff.mp n,pow_zero]

end SmithLayers.Pins
