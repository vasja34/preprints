module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace DensityBarriers

/-- Exact modular witness multiplicity `C_m(w, s) = #{u < m : gcd(u, s, m) = 1 ∧ u*s ≡ u^2 + w [MOD m]}`. -/
def localCount (m w s : ℕ) : ℕ :=
  ((Finset.range m).filter (fun u =>
    Nat.gcd (Nat.gcd u s) m = 1 ∧ (u * s) % m = (u * u + w) % m)).card

/-- Binary admissibility map `A_m(w, s) = 1[C_m(w, s) > 0]`. -/
def localMap (m w s : ℕ) : ℕ :=
  if 0 < localCount m w s then 1 else 0

/-- Row density `d_m(w) = ∑_{s < m} A_m(w, s)`. -/
def localDensity (m w : ℕ) : ℕ :=
  ∑ s ∈ Finset.range m, localMap m w s

/-- Reduction lemma `gcd (u % d) d = gcd u d`. -/
theorem gcd_mod_right (u d : ℕ) : Nat.gcd (u % d) d = Nat.gcd u d := by
  rw [← Nat.gcd_rec d u, Nat.gcd_comm]

/-- Helper loop for `localAdmissible`: checks whether some `u ≤ k` witnesses `(m, w, s)`. -/
def localAdmissibleLoop (m w s : ℕ) : ℕ → Bool
  | 0 => Nat.gcd s m == 1 && w % m == 0
  | u' + 1 =>
    if Nat.gcd (Nat.gcd (u' + 1) s) m == 1 &&
       ((u' + 1) * s) % m == ((u' + 1) * (u' + 1) + w) % m then
      true
    else localAdmissibleLoop m w s u'

/-- Fast boolean version of `localMap` using additive congruence `u*s ≡ u^2 + w (mod m)`. -/
def localAdmissible (m w s : ℕ) : Bool :=
  match m with
  | 0 => false
  | m' + 1 => localAdmissibleLoop (m' + 1) w s m'

theorem local_admissible_loop_iff (m w s k : ℕ) :
    localAdmissibleLoop m w s k = true ↔
    ∃ u ≤ k, Nat.gcd (Nat.gcd u s) m = 1 ∧ (u * s) % m = (u * u + w) % m := by
  induction k with
  | zero =>
    simp only [localAdmissibleLoop, Bool.and_eq_true, beq_iff_eq, Nat.le_zero,
               exists_eq_left, Nat.gcd_zero_left, zero_mul, zero_add]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  | succ k ih =>
    simp only [localAdmissibleLoop]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨fun _ => ⟨k + 1, le_rfl, h⟩, fun _ => rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨u, hu, h1, h2⟩
        exact ⟨u, Nat.le_succ_of_le hu, h1, h2⟩
      · rintro ⟨u, hu, h1, h2⟩
        rcases Nat.lt_or_eq_of_le hu with hlt | rfl
        · exact ⟨u, Nat.le_of_lt_succ hlt, h1, h2⟩
        · exfalso
          apply h
          simp [h1, h2]

/-- Exact equivalence between fast boolean `localAdmissible` and mathematical `0 < localCount`. -/
theorem local_admissible_iff (m w s : ℕ) (hm : 0 < m) :
    localAdmissible m w s = true ↔ 0 < localCount m w s := by
  cases m with
  | zero => omega
  | succ m' =>
    unfold localAdmissible localCount
    rw [local_admissible_loop_iff, Finset.card_pos]
    constructor
    · rintro ⟨u, hu, h1, h2⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1, h2⟩⟩
    · rintro ⟨u, hu⟩
      rcases Finset.mem_filter.mp hu with ⟨hr, h1, h2⟩
      exact ⟨u, Nat.le_of_lt_succ (Finset.mem_range.mp hr), h1, h2⟩

/-- Closed-form test for quadratic residues modulo `64`. -/
def isSqMod64 (x : ℕ) : Bool :=
  x % 8 == 1 || x % 32 == 4 || x % 64 == 16 || x % 64 == 0

/-- O(1) arithmetic characterization of admissibility modulo `64`. -/
def mod64Bit (w s : ℕ) : Bool :=
  if w % 2 == 0 then
    s % 2 == 1
  else if s % 2 == 1 then
    false
  else
    let t := (s % 64) / 2
    isSqMod64 ((t * t + 64 - w % 64) % 64)

/-- Multiplicative inverse modulo `64` for odd residues via 3 Newton steps. -/
def invOdd64 (s : ℕ) : ℕ :=
  let s0 := s % 64
  let x1 := (1 * (2 + 64 - s0 % 64)) % 64
  let x2 := (x1 * (2 + 64 - (s0 * x1) % 64)) % 64
  (x2 * (2 + 64 - (s0 * x2) % 64)) % 64

/-- Five-step fixed-point Hensel lift producing an even solution `u` to `u*s ≡ u^2 + w (mod 64)` for even `w`, odd `s`. -/
def henselEven64 (w s : ℕ) : ℕ :=
  let inv := invOdd64 s
  let w0 := w % 64
  let u1 := (w0 * inv) % 64
  let u2 := ((u1 * u1 + w0) * inv) % 64
  let u3 := ((u2 * u2 + w0) * inv) % 64
  let u4 := ((u3 * u3 + w0) * inv) % 64
  ((u4 * u4 + w0) * inv) % 64

/-- Witness square root modulo `64` for residues passing `isSqMod64`. -/
def sqrtMod64Loop (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | r' + 1 => if ((r' + 1) * (r' + 1)) % 64 == x % 64 then r' + 1 else sqrtMod64Loop x r'

def sqrtMod64 (x : ℕ) : ℕ := sqrtMod64Loop x 32

theorem is_sq_mod64_sound :
    ∀ x : Fin 64, isSqMod64 x.val = true → (sqrtMod64 x.val * sqrtMod64 x.val) % 64 = x.val := by
  decide

theorem is_sq_mod64_complete :
    ∀ r : Fin 64, isSqMod64 ((r.val * r.val) % 64) = true := by
  decide

theorem inv_odd64_spec :
    ∀ s : Fin 32, ((2 * s.val + 1) * invOdd64 (2 * s.val + 1)) % 64 = 1 := by
  decide

theorem hensel_even64_spec :
    ∀ w : Fin 32, ∀ s : Fin 32,
      let u := henselEven64 (2 * w.val) (2 * s.val + 1)
      u < 64 ∧ (u * (2 * s.val + 1)) % 64 = (u * u + 2 * w.val) % 64 := by
  decide

/-- Exact equivalence between O(1) `mod64Bit` and mathematical `0 < localCount 64 w s` for all `w, s : ℕ`. -/
theorem mod64_bit_spec (w s : ℕ) :
    mod64Bit w s = true ↔ 0 < localCount 64 w s := by
  have hgcd_odd : ∀ a : ℕ, a % 2 = 1 → Nat.gcd a 64 = 1 := by
    intro a ha
    have hcop2 : Nat.Coprime a 2 := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, ha]
      decide
    simpa [show (64 : ℕ) = 2 ^ 6 by decide] using hcop2.pow_right 6
  unfold mod64Bit
  by_cases hw : w % 2 = 0
  · simp only [hw, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hs
      have hwm : (w % 64) % 2 = 0 := by omega
      have hsm : (s % 64) % 2 = 1 := by omega
      let w0 : Fin 32 := ⟨(w % 64) / 2, by omega⟩
      let s0 : Fin 32 := ⟨(s % 64) / 2, by omega⟩
      have hw_eq : 2 * w0.val = w % 64 := by dsimp [w0]; omega
      have hs_eq : 2 * s0.val + 1 = s % 64 := by dsimp [s0]; omega
      have hspec := hensel_even64_spec w0 s0
      dsimp only at hspec
      rw [hw_eq, hs_eq] at hspec
      set u := henselEven64 (w % 64) (s % 64)
      unfold localCount
      rw [Finset.card_pos]
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hspec.1, ?_, ?_⟩⟩
      · have hs64 : Nat.gcd s 64 = 1 := hgcd_odd s hs
        have h1 : Nat.gcd (Nat.gcd u s) 64 ∣ Nat.gcd s 64 := by
          rw [Nat.gcd_assoc]
          exact Nat.gcd_dvd_right u (Nat.gcd s 64)
        rw [hs64] at h1
        exact Nat.eq_one_of_dvd_one h1
      · have h1 : (u * s) % 64 = (u * (s % 64)) % 64 :=
          (Nat.ModEq.refl u).mul (Nat.mod_modEq s 64).symm
        have h2 : (u * u + w) % 64 = (u * u + w % 64) % 64 :=
          (Nat.ModEq.refl (u * u)).add (Nat.mod_modEq w 64).symm
        rw [h1, h2, hspec.2]
    · intro hpos
      unfold localCount at hpos
      rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
      rcases Finset.mem_filter.mp hu with ⟨_, hgcd, hcong⟩
      by_contra hs
      have hseven : s % 2 = 0 := by omega
      by_cases hu2 : u % 2 = 0
      · have hd2 : 2 ∣ Nat.gcd (Nat.gcd u s) 64 :=
          Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hu2) (Nat.dvd_of_mod_eq_zero hseven))
            (by decide)
        rw [hgcd] at hd2
        omega
      · have hu1 : u % 2 = 1 := by omega
        have hmod2 : (u * s) % 2 = (u * u + w) % 2 := by
          have := congrArg (· % 2) hcong
          simpa [Nat.mod_mod_of_dvd _ (show 2 ∣ 64 by decide)] using this
        have h1 : (u * s) % 2 = 0 := by rw [Nat.mul_mod, hseven]; omega
        have h2 : (u * u + w) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod, hu1, hw]
        omega
  · have hw1 : w % 2 = 1 := by omega
    have hwf : (w % 2 == 0) = false := by simp [hw1]
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : s % 2 = 1
    · simp only [hs, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hpos
      unfold localCount at hpos
      rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
      rcases Finset.mem_filter.mp hu with ⟨_, _, hcong⟩
      have hmod2 : (u * s) % 2 = (u * u + w) % 2 := by
        have := congrArg (· % 2) hcong
        simpa [Nat.mod_mod_of_dvd _ (show 2 ∣ 64 by decide)] using this
      have h1 : (u * s) % 2 = u % 2 := by rw [Nat.mul_mod, hs]; omega
      have h2 : (u * u + w) % 2 = (u % 2 + 1) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, hw1]
        rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;> simp [*]
      omega
    · have hs0 : s % 2 = 0 := by omega
      have hsf : (s % 2 == 1) = false := by simp [hs0]
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      set t := (s % 64) / 2
      have h2t : 2 * t = s % 64 := by dsimp [t]; omega
      constructor
      · intro hsq
        let x0 : Fin 64 := ⟨(t * t + 64 - w % 64) % 64, Nat.mod_lt _ (by decide)⟩
        have hx0 : isSqMod64 x0.val = true := by
          simpa [x0, isSqMod64, Nat.mod_mod_of_dvd _ (show 8 ∣ 64 by decide),
                 Nat.mod_mod_of_dvd _ (show 32 ∣ 64 by decide)] using hsq
        have hr := is_sq_mod64_sound x0 hx0
        set r := sqrtMod64 x0.val
        set u := (t + 64 - r % 64) % 64
        have hu_lt : u < 64 := Nat.mod_lt _ (by decide)
        have hcong : (u * s) % 64 = (u * u + w) % 64 := by
          have hr_eq : (r * r) % 64 = (t * t + 64 - w % 64) % 64 := by
            simpa [x0] using hr
          have hstep : (u * (2 * t) + r * r) % 64 = (u * u + t * t) % 64 := by
            have hmod_u : u + r % 64 ≡ t [MOD 64] := by
              change (u + r % 64) % 64 = t % 64
              dsimp only [u]
              have hle : r % 64 ≤ t + 64 := by omega
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hle, Nat.add_mod_right]
            have hmod_r : r % 64 ≡ r [MOD 64] := Nat.mod_modEq r 64
            have h1 : u + r ≡ t [MOD 64] := (Nat.ModEq.refl u).add hmod_r.symm |>.trans hmod_u
            have hsq1 : (u + r) * (u + r) ≡ t * t [MOD 64] := h1.mul h1
            have hlin2 : (u + r) * (2 * u) ≡ t * (2 * u) [MOD 64] := h1.mul_right (2 * u)
            -- (u*u + 2*u*r + r*r) + t*(2*u) ≡ t*t + (u + r)*(2*u) = t*t + 2*u*u + 2*u*r
            have hcomb := hsq1.add hlin2.symm
            have hL : (u + r) * (u + r) + t * (2 * u) = (u * (2 * t) + r * r) + (u * u + 2 * u * r) := by ring
            have hR : t * t + (u + r) * (2 * u) = (u * u + t * t) + (u * u + 2 * u * r) := by ring
            rw [hL, hR] at hcomb
            exact Nat.ModEq.add_right_cancel' (u * u + 2 * u * r) hcomb
          have hwm : w % 64 ≤ t * t + 64 := by omega
          have hadd : (u * (2 * t) + r * r + w % 64) % 64 = (u * u + t * t + w % 64) % 64 := by
            rw [Nat.add_mod, hstep, ← Nat.add_mod]
          have hadd2 : (u * (2 * t) + (t * t + 64 - w % 64) + w % 64) % 64 =
              (u * u + t * t + w % 64) % 64 := by
            have h1 : (u * (2 * t) + r * r) % 64 = (u * (2 * t) + (t * t + 64 - w % 64)) % 64 := by
              rw [Nat.add_mod, hr_eq, ← Nat.add_mod]
            rw [Nat.add_mod, ← h1, ← Nat.add_mod, hadd]
          have hsimp : u * (2 * t) + (t * t + 64 - w % 64) + w % 64 = u * (2 * t) + t * t + 64 := by
            omega
          rw [hsimp, Nat.add_mod_right] at hadd2
          have hcancel : u * (2 * t) ≡ u * u + w % 64 [MOD 64] := by
            apply Nat.ModEq.add_right_cancel' (t * t)
            change (u * (2 * t) + t * t) % 64 = (u * u + w % 64 + t * t) % 64
            rw [show u * u + w % 64 + t * t = u * u + t * t + w % 64 by ring]
            exact hadd2
          have h1 : (u * s) % 64 = (u * (2 * t)) % 64 := by
            rw [h2t]
            exact (Nat.ModEq.refl u).mul (Nat.mod_modEq s 64).symm
          have h2 : (u * u + w) % 64 = (u * u + w % 64) % 64 :=
            (Nat.ModEq.refl (u * u)).add (Nat.mod_modEq w 64).symm
          rw [h1, h2]
          exact hcancel
        have hu_odd : u % 2 = 1 := by
          have hmod2 : (u * s) % 2 = (u * u + w) % 2 := by
            have := congrArg (· % 2) hcong
            simpa [Nat.mod_mod_of_dvd _ (show 2 ∣ 64 by decide)] using this
          have h1 : (u * s) % 2 = 0 := by rw [Nat.mul_mod, hs0]; omega
          rw [h1, Nat.add_mod, Nat.mul_mod, hw1] at hmod2
          rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
          · simp [hu0] at hmod2
          · exact hu1
        unfold localCount
        rw [Finset.card_pos]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, ?_, hcong⟩⟩
        have hu64 : Nat.gcd u 64 = 1 := hgcd_odd u hu_odd
        have h1 : Nat.gcd (Nat.gcd u s) 64 ∣ Nat.gcd u 64 :=
          Nat.gcd_dvd_gcd_of_dvd_left 64 (Nat.gcd_dvd_left u s)
        rw [hu64] at h1
        exact Nat.eq_one_of_dvd_one h1
      · intro hpos
        unfold localCount at hpos
        rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
        rcases Finset.mem_filter.mp hu with ⟨hu_mem, _, hcong⟩
        have hu_lt : u < 64 := Finset.mem_range.mp hu_mem
        set r := (t + 64 - u) % 64
        have hrr : (r * r) % 64 = (t * t + 64 - w % 64) % 64 := by
          have h1 : u + r ≡ t [MOD 64] := by
            change (u + (t + 64 - u) % 64) % 64 = t % 64
            have hle : u ≤ t + 64 := by omega
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le hle, Nat.add_mod_right]
          have hsq1 : (u + r) * (u + r) ≡ t * t [MOD 64] := h1.mul h1
          have hlin2 : (u + r) * (2 * u) ≡ t * (2 * u) [MOD 64] := h1.mul_right (2 * u)
          have hcomb := hsq1.add hlin2.symm
          have hL : (u + r) * (u + r) + t * (2 * u) = (u * (2 * t) + r * r) + (u * u + 2 * u * r) := by ring
          have hR : t * t + (u + r) * (2 * u) = (u * u + t * t) + (u * u + 2 * u * r) := by ring
          rw [hL, hR] at hcomb
          have hstep : u * (2 * t) + r * r ≡ u * u + t * t [MOD 64] :=
            Nat.ModEq.add_right_cancel' (u * u + 2 * u * r) hcomb
          have hcong2 : u * (2 * t) ≡ u * u + w % 64 [MOD 64] := by
            change (u * (2 * t)) % 64 = (u * u + w % 64) % 64
            have ha : (u * (2 * t)) % 64 = (u * s) % 64 := by
              rw [h2t]
              exact (Nat.ModEq.refl u).mul (Nat.mod_modEq s 64)
            have hb : (u * u + w % 64) % 64 = (u * u + w) % 64 :=
              (Nat.ModEq.refl (u * u)).add (Nat.mod_modEq w 64)
            rw [ha, hb, hcong]
          have hstep2 : (u * u + w % 64) + r * r ≡ u * u + t * t [MOD 64] :=
            (hcong2.symm.add_right (r * r)).trans hstep
          have hcancel : w % 64 + r * r ≡ t * t [MOD 64] :=
            Nat.ModEq.add_left_cancel' (u * u) (by simpa [add_assoc] using hstep2)
          have hwm : w % 64 ≤ t * t + 64 := by omega
          have hgoal : r * r + w % 64 ≡ (t * t + 64 - w % 64) + w % 64 [MOD 64] := by
            rw [Nat.sub_add_cancel hwm]
            change (r * r + w % 64) % 64 = (t * t + 64) % 64
            rw [Nat.add_mod_right, add_comm]
            exact hcancel
          exact Nat.ModEq.add_right_cancel' (w % 64) hgoal
        let r0 : Fin 64 := ⟨r, Nat.mod_lt _ (by decide)⟩
        have hcomp := is_sq_mod64_complete r0
        simpa [r0, hrr] using hcomp

/-- Row nonzero count on modulus `m` via `localAdmissible`. -/
def localRowCount (m w : ℕ) : ℕ :=
  let rec go (s acc : ℕ) : ℕ :=
    match s with
    | 0 => acc
    | s' + 1 => go s' (acc + if localAdmissible m w s' then 1 else 0)
  go m 0

/-- O(64) mod-64 row count via `mod64Bit`. -/
def mod64RowCount (w : ℕ) : ℕ :=
  let rec go (s acc : ℕ) : ℕ :=
    match s with
    | 0 => acc
    | s' + 1 => go s' (acc + if mod64Bit w s' then 1 else 0)
  go 64 0

/-- Exact CRT multiplicativity of `localCount` on coprime moduli `a, b`. -/
theorem crt_local_count_mul (a b w s : ℕ) (ha : 0 < a) (hb : 0 < b) (cp : a.Coprime b) :
    localCount (a * b) w s = localCount a w s * localCount b w s := by
  unfold localCount
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => (u % a, u % b)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hu ⊢
    rcases hu with ⟨_, hgcd, hcong⟩
    have hgcd_part : ∀ d : ℕ, d ∣ a * b → Nat.gcd (Nat.gcd (u % d) s) d = 1 := by
      intro d hdvd
      have h1 : Nat.gcd (Nat.gcd u s) d ∣ Nat.gcd (Nat.gcd u s) (a * b) :=
        Nat.gcd_dvd_gcd_of_dvd_right _ hdvd
      rw [hgcd] at h1
      have h2 := Nat.eq_one_of_dvd_one h1
      have h3 : Nat.gcd (Nat.gcd (u % d) s) d = Nat.gcd (Nat.gcd u s) d := by
        rw [Nat.gcd_assoc, Nat.gcd_comm s d, ← Nat.gcd_assoc, gcd_mod_right]
        rw [Nat.gcd_assoc, Nat.gcd_comm d s, ← Nat.gcd_assoc]
      rw [h3, h2]
    have hmod_part : ∀ d : ℕ, d ∣ a * b → (u % d * s) % d = (u % d * (u % d) + w) % d := by
      intro d hdvd
      have hred : u * s ≡ u * u + w [MOD d] := Nat.ModEq.of_dvd hdvd hcong
      have hu : u % d ≡ u [MOD d] := Nat.mod_modEq u d
      have hlhs : u % d * s ≡ u * s [MOD d] := hu.mul_right s
      have hrhs : u % d * (u % d) + w ≡ u * u + w [MOD d] := (hu.mul hu).add_right w
      exact hlhs.trans (hred.trans hrhs.symm)
    exact ⟨⟨Nat.mod_lt u ha, hgcd_part a (dvd_mul_right a b), hmod_part a (dvd_mul_right a b)⟩,
           ⟨Nat.mod_lt u hb, hgcd_part b (dvd_mul_left b a), hmod_part b (dvd_mul_left b a)⟩⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
    have h1 : u₁ ≡ u₂ [MOD a] := congrArg Prod.fst heq
    have h2 : u₁ ≡ u₂ [MOD b] := congrArg Prod.snd heq
    have h12 : u₁ ≡ u₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨h1, h2⟩
    change u₁ % (a * b) = u₂ % (a * b) at h12
    rw [Nat.mod_eq_of_lt hu₁.1, Nat.mod_eq_of_lt hu₂.1] at h12
    exact h12
  · rintro ⟨ua, ub⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem with ⟨⟨hua, hga, hca⟩, ⟨hub, hgb, hcb⟩⟩
    let cr := Nat.chineseRemainder cp ua ub
    let u0 := cr.val % (a * b)
    refine ⟨u0, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hlt : u0 < a * b := Nat.mod_lt _ (Nat.mul_pos ha hb)
      have hma : u0 ≡ ua [MOD a] :=
        (Nat.mod_modEq cr.val (a * b) |>.of_dvd (dvd_mul_right a b)).trans cr.property.1
      have hmb : u0 ≡ ub [MOD b] :=
        (Nat.mod_modEq cr.val (a * b) |>.of_dvd (dvd_mul_left b a)).trans cr.property.2
      have hg_ab : Nat.gcd (Nat.gcd u0 s) (a * b) = 1 := by
        apply Nat.Coprime.mul_right
        · have : Nat.gcd (Nat.gcd u0 s) a = Nat.gcd (Nat.gcd ua s) a := by
            rw [Nat.gcd_assoc, Nat.gcd_comm s a, ← Nat.gcd_assoc]
            rw [Nat.gcd_assoc ua s a, Nat.gcd_comm s a, ← Nat.gcd_assoc]
            have hm : u0 % a = ua % a := hma
            rw [← gcd_mod_right u0 a, hm, gcd_mod_right]
          exact this.trans hga
        · have : Nat.gcd (Nat.gcd u0 s) b = Nat.gcd (Nat.gcd ub s) b := by
            rw [Nat.gcd_assoc, Nat.gcd_comm s b, ← Nat.gcd_assoc]
            rw [Nat.gcd_assoc ub s b, Nat.gcd_comm s b, ← Nat.gcd_assoc]
            have hm : u0 % b = ub % b := hmb
            rw [← gcd_mod_right u0 b, hm, gcd_mod_right]
          exact this.trans hgb
      have hmod_ab : (u0 * s) % (a * b) = (u0 * u0 + w) % (a * b) := by
        apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
        constructor
        · exact (hma.mul_right s).trans (hca.trans ((hma.mul hma).add_right w).symm)
        · exact (hmb.mul_right s).trans (hcb.trans ((hmb.mul hmb).add_right w).symm)
      exact ⟨hlt, hg_ab, hmod_ab⟩
    · apply Prod.ext
      · have hma : u0 % a = ua % a :=
          (Nat.mod_modEq cr.val (a * b) |>.of_dvd (dvd_mul_right a b)).trans cr.property.1
        rw [Nat.mod_eq_of_lt hua] at hma
        exact hma
      · have hmb : u0 % b = ub % b :=
          (Nat.mod_modEq cr.val (a * b) |>.of_dvd (dvd_mul_left b a)).trans cr.property.2
        rw [Nat.mod_eq_of_lt hub] at hmb
        exact hmb

/-- Exact CRT multiplicativity of the binary admissibility map `A_{a*b}(w, s) = A_a(w, s) * A_b(w, s)`. -/
theorem crt_local_map_mul (a b w s : ℕ) (ha : 0 < a) (hb : 0 < b) (cp : a.Coprime b) :
    localMap (a * b) w s = localMap a w s * localMap b w s := by
  unfold localMap
  rw [crt_local_count_mul a b w s ha hb cp]
  by_cases h1 : 0 < localCount a w s <;> by_cases h2 : 0 < localCount b w s
  · simp [h1, h2, Nat.mul_pos h1 h2]
  · have h20 : localCount b w s = 0 := by omega
    simp [h1, h20]
  · have h10 : localCount a w s = 0 := by omega
    simp [h2, h10]
  · have h10 : localCount a w s = 0 := by omega
    simp [h10]

/-- Dyadic harmonic-order band presence for row `w` on modulus `64`. -/
def hasBand64 (w p : ℕ) : Bool :=
  let half := p / 2
  let rec checkJ (j : ℕ) : Bool :=
    match j with
    | 0 => false
    | j' + 1 =>
      let rec sumStep (t acc : ℕ) (off : ℕ) : ℕ :=
        match t with
        | 0 => acc
        | t' + 1 => sumStep t' (acc + if mod64Bit w (off + t' * p) then 1 else 0) off
      let s1 := sumStep (64 / p) 0 j'
      let s2 := sumStep (64 / p) 0 (j' + half)
      if s1 != s2 then true else checkJ j'
  checkJ half

/-- Exact mod-64 dyadic-order coverage: rows `{1, 3, 5}` cover all 6 non-trivial dyadic bands `{2, 4, 8, 16, 32, 64}` while no two rows suffice. -/
theorem mod64_three_rows_minimal :
    (∀ p ∈ [2, 4, 8, 16, 32, 64],
      hasBand64 1 p || hasBand64 3 p || hasBand64 5 p) ∧
    (∀ w1 w2 : Fin 8,
      ¬ (∀ p ∈ [2, 4, 8, 16, 32, 64],
        hasBand64 w1.val p || hasBand64 w2.val p)) := by decide

/-- Exact mod-64 row-band periodicity modulo 8: every row `w < 64` has the exact same dyadic bands as `w % 8`. -/
theorem mod64_bands_mod8 :
    ∀ w : Fin 64, ∀ p ∈ [2, 4, 8, 16, 32, 64],
      hasBand64 w.val p = hasBand64 (w.val % 8) p := by decide

/-- Exact mod-64 row density profile: 32 for even `w`, 4 for `w ≡ 1 [MOD 4]`, 8 for `w ≡ 3 [MOD 4]`. -/
theorem mod64_density_values :
    ∀ w : Fin 64,
      mod64RowCount w.val =
        if w.val % 2 = 0 then 32 else if w.val % 4 = 1 then 4 else 8 := by decide

/-- Exact local nonzero counts on the seven CRT axes `(64, 3, 5, 7, 11, 13, 17)`. -/
theorem local_nonzero_counts :
    (∑ w ∈ Finset.range 64, mod64RowCount w) = 1216 ∧
    ((List.range 3).foldl (fun acc w => acc + localRowCount 3 w) 0 = 5) ∧
    ((List.range 5).foldl (fun acc w => acc + localRowCount 5 w) 0 = 14) ∧
    ((List.range 7).foldl (fun acc w => acc + localRowCount 7 w) 0 = 27) ∧
    ((List.range 11).foldl (fun acc w => acc + localRowCount 11 w) 0 = 65) ∧
    ((List.range 13).foldl (fun acc w => acc + localRowCount 13 w) 0 = 90) ∧
    ((List.range 17).foldl (fun acc w => acc + localRowCount 17 w) 0 = 152) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hrew : (∑ w ∈ Finset.range 64, mod64RowCount w) =
      ∑ w ∈ Finset.range 64, (if w % 2 = 0 then 32 else if w % 4 = 1 then 4 else 8) := by
    apply Finset.sum_congr rfl
    intro w hw
    exact mod64_density_values ⟨w, Finset.mem_range.mp hw⟩
  rw [hrew]
  decide

/-- Exact global CRT tensor products for `M = 64 * 3 * 5 * 7 * 11 * 13 * 17`. -/
theorem global_map_invariants :
    64 * 3 * 5 * 7 * 11 * 13 * 17 = 16336320 ∧
    11 * 2 * 3 * 4 * 6 * 7 * 9 = 99792 ∧
    1216 * 5 * 14 * 27 * 65 * 90 * 152 = 2043595008000 ∧
    33 * 3 * 5 * 7 * 11 * 13 * 17 = 8423415 ∧
    32 * 2 * 4 * 6 * 10 * 12 * 16 = 2949120 ∧
    2 ^ 7 = 128 ∧
    3 ^ 7 = 2187 := by decide

end DensityBarriers
