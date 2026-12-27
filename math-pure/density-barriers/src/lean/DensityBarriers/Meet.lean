module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DensityBarriers

/-- CRT recombination of two coprime coordinate congruences into a single sum modulo `u * v`. -/
theorem common (s a b u v : ℕ) (cp : u.Coprime v)
    (x : s ≡ a * v [MOD u]) (y : s ≡ b * u [MOD v]) :
    s ≡ a * v + b * u [MOD u * v] := by
  have U : 0 ≡ b * u [MOD u] := by simp [Nat.ModEq]
  have V : 0 ≡ a * v [MOD v] := by simp [Nat.ModEq]
  apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
  exact ⟨by simpa using x.add U, by simpa using V.add y⟩

/-- Strict upper bound `a*v + b*u < 2*(u*v)` for canonical residues `a < u`, `b < v`. -/
theorem two_terms (a b u v : ℕ) (l : a < u) (r : b < v) : a * v + b * u < 2 * (u * v) := by
  have x := Nat.mul_lt_mul_of_pos_right l (by omega : 0 < v)
  have y := Nat.mul_lt_mul_of_pos_right r (by omega : 0 < u)
  nlinarith

/-- Carry decomposition: given `s < W`, `t < 2*L`, and `s ≡ t [MOD L]`, `s + L = t + z*L` with `z ≤ W/L + 1`. -/
theorem carry (s t L W : ℕ) (h : 0 < L) (lt : s < W) (cap : t < 2 * L)
    (eq : s ≡ t [MOD L]) :
    ∃ z, z ≤ W / L + 1 ∧ s + L = t + z * L := by
  have hi : t / L < 2 := (Nat.div_lt_iff_lt_mul h).mpr cap
  have b : s / L ≤ W / L := Nat.div_le_div_right lt.le
  have el := Nat.mod_add_div s L
  have er := Nat.mod_add_div t L
  change s % L = t % L at eq
  by_cases m : t / L = 0
  · refine ⟨s / L + 1, by omega, ?_⟩
    rw [m, mul_zero] at er
    rw [add_mul, one_mul, mul_comm (s / L)]
    omega
  · refine ⟨s / L, by omega, ?_⟩
    have eq1 : t / L = 1 := le_antisymm (Nat.le_of_lt_succ hi) (Nat.one_le_iff_ne_zero.mpr m)
    rw [eq1, mul_one] at er
    rw [mul_comm (s / L)]
    omega

/-- Exact uniqueness and sharp ceiling `κ ≤ ceil(W / (u*v))` for two-table CRT address decomposition. -/
theorem carry_unique (u v W s : ℕ) (hu : 0 < u) (hv : 0 < v) (cp : u.Coprime v)
    (hW : 1 ≤ W) (hs : s < W) :
    ∃! p : ℕ × ℕ × ℕ,
      p.1 < u ∧ p.2.1 < v ∧ p.2.2 ≤ (W + u * v - 1) / (u * v) ∧
      s + u * v = p.1 * v + p.2.1 * u + p.2.2 * (u * v) := by
  let _ : NeZero u := ⟨Nat.ne_of_gt hu⟩
  let _ : NeZero v := ⟨Nat.ne_of_gt hv⟩
  let L := u * v
  have hL : 0 < L := Nat.mul_pos hu hv
  let invV : (ZMod u)ˣ := (ZMod.unitOfCoprime v cp.symm)⁻¹
  let invU : (ZMod v)ˣ := (ZMod.unitOfCoprime u cp)⁻¹
  let a : ℕ := ((invV : ZMod u) * (s : ZMod u)).val
  let b : ℕ := ((invU : ZMod v) * (s : ZMod v)).val
  have ha : a < u := ZMod.val_lt _
  have hb : b < v := ZMod.val_lt _
  have hxa : s ≡ a * v [MOD u] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [a]
    rw [ZMod.natCast_zmod_val]
    have hmul : (invV : ZMod u) * (v : ZMod u) = 1 := by
      have : invV * ZMod.unitOfCoprime v cp.symm = 1 := inv_mul_cancel _
      simp [invV]
    calc (s : ZMod u) = 1 * (s : ZMod u) := by ring
      _ = ((invV : ZMod u) * (v : ZMod u)) * (s : ZMod u) := by rw [hmul]
      _ = (invV : ZMod u) * (s : ZMod u) * (v : ZMod u) := by ring
  have hxb : s ≡ b * u [MOD v] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [b]
    rw [ZMod.natCast_zmod_val]
    have hmul : (invU : ZMod v) * (u : ZMod v) = 1 := by
      have : invU * ZMod.unitOfCoprime u cp = 1 := inv_mul_cancel _
      simp [invU]
    calc (s : ZMod v) = 1 * (s : ZMod v) := by ring
      _ = ((invU : ZMod v) * (u : ZMod v)) * (s : ZMod v) := by rw [hmul]
      _ = (invU : ZMod v) * (s : ZMod v) * (u : ZMod v) := by ring
  have hmod : s ≡ a * v + b * u [MOD L] := common s a b u v cp hxa hxb
  have hcap : a * v + b * u < 2 * L := two_terms a b u v ha hb
  have hhi : (a * v + b * u) / L < 2 := (Nat.div_lt_iff_lt_mul hL).mpr hcap
  have el := Nat.mod_add_div s L
  have er := Nat.mod_add_div (a * v + b * u) L
  change s % L = (a * v + b * u) % L at hmod
  let k : ℕ := if (a * v + b * u) / L = 0 then s / L + 1 else s / L
  have hk_bound : k ≤ (W + L - 1) / L := by
    have hs1 : s + L ≤ W + L - 1 := by omega
    have hdiv : (s + L) / L ≤ (W + L - 1) / L := Nat.div_le_div_right hs1
    rw [Nat.add_div_right s hL] at hdiv
    dsimp only [k]
    split_ifs <;> omega
  have hk_eq : s + L = a * v + b * u + k * L := by
    dsimp only [k]
    split_ifs with hm
    · rw [hm, mul_zero] at er
      rw [add_mul, one_mul, mul_comm (s / L)]
      omega
    · have eq1 : (a * v + b * u) / L = 1 :=
        le_antisymm (Nat.le_of_lt_succ hhi) (Nat.one_le_iff_ne_zero.mpr hm)
      rw [eq1, mul_one] at er
      rw [mul_comm (s / L)]
      omega
  refine ⟨(a, b, k), ⟨ha, hb, hk_bound, hk_eq⟩, ?_⟩
  rintro ⟨a', b', k'⟩ ⟨ha', hb', _, heq'⟩
  dsimp only at ha' hb' heq'
  have hsame : a' * v + b' * u + k' * (u * v) = a * v + b * u + k * (u * v) := by
    dsimp only [L] at hk_eq
    linarith [hk_eq, heq']
  have ha_eq : a' = a := by
    have hcast := congrArg (fun x : ℕ => (x : ZMod u)) hsame
    push_cast at hcast
    have hzero : (u : ZMod u) = 0 := ZMod.natCast_self u
    simp only [hzero, mul_zero, zero_mul, add_zero] at hcast
    have h1 : a' * v ≡ a * v [MOD u] :=
      (ZMod.natCast_eq_natCast_iff (a' * v) (a * v) u).mp (by push_cast; exact hcast)
    have h2 : a' ≡ a [MOD u] := Nat.ModEq.cancel_right_of_coprime cp h1
    change a' % u = a % u at h2
    rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt ha] at h2
    exact h2
  have hb_eq : b' = b := by
    have hcast := congrArg (fun x : ℕ => (x : ZMod v)) hsame
    push_cast at hcast
    have hzero : (v : ZMod v) = 0 := ZMod.natCast_self v
    simp only [hzero, mul_zero, add_zero, zero_add] at hcast
    have h1 : b' * u ≡ b * u [MOD v] :=
      (ZMod.natCast_eq_natCast_iff (b' * u) (b * u) v).mp (by push_cast; exact hcast)
    have h2 : b' ≡ b [MOD v] := Nat.ModEq.cancel_right_of_coprime cp.symm h1
    change b' % v = b % v at h2
    rw [Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hb] at h2
    exact h2
  have hk_eq' : k' = k := by
    subst ha_eq; subst hb_eq
    have : k' * (u * v) = k * (u * v) := by omega
    exact Nat.eq_of_mul_eq_mul_right hL this
  simp [ha_eq, hb_eq, hk_eq']

/-- Lifting a carry identity along stride `d` and offset `r`. -/
theorem branch (r d l i j k b s : ℕ) (eq : s + l = i + j + k * l)
    (a : b = r + d * s) :
    b + d * l = r + d * i + d * j + k * (d * l) := by
  rw [a, add_assoc, ← mul_add, eq]
  ring

/-- Binomial linearization `(a + b*m)^(k + 1) ≡ a^(k + 1) + (k + 1)*a^k*b*m [MOD m^2]`. -/
theorem binlinear (a b m k : ℕ) :
    (a + b * m) ^ (k + 1) ≡ a ^ (k + 1) + (k + 1) * a ^ k * b * m [MOD m * m] := by
  induction k with
  | zero => simp [pow_one, Nat.ModEq]
  | succ k ih =>
    rw [pow_succ (a + b * m) (k + 1)]
    refine (ih.mul_right (a + b * m)).trans ?_
    have z : (a ^ (k + 1) + (k + 1) * a ^ k * b * m) * (a + b * m) =
        a ^ (k + 1 + 1) + (k + 1 + 1) * a ^ (k + 1) * b * m + ((k + 1) * a ^ k * b * b) * (m * m) := by
      ring
    rw [z]
    simp [Nat.ModEq]

/-- Vanishing of the linear `m`-term when exponent equals modulus `k + 1`. -/
theorem vanish (a b k : ℕ) :
    (a + b * (k + 1)) ^ (k + 1) ≡ a ^ (k + 1) [MOD (k + 1) * (k + 1)] := by
  refine (binlinear a b (k + 1) k).trans ?_
  rw [show (k + 1) * a ^ k * b * (k + 1) = (a ^ k * b) * ((k + 1) * (k + 1)) by ring]
  simp [Nat.ModEq]

/-- Modulo-`N^2` erasure obstruction: `a ≡ b [MOD N]` implies `a^N ≡ b^N [MOD N^2]`. -/
theorem lift (a b k : ℕ) (e : a ≡ b [MOD k + 1]) :
    a ^ (k + 1) ≡ b ^ (k + 1) [MOD (k + 1) * (k + 1)] := by
  have fa := vanish (a % (k + 1)) (a / (k + 1)) k
  have fb := vanish (b % (k + 1)) (b / (k + 1)) k
  rw [mul_comm (a / (k + 1)), Nat.mod_add_div] at fa
  rw [mul_comm (b / (k + 1)), Nat.mod_add_div] at fb
  change a % (k + 1) = b % (k + 1) at e
  rw [e] at fa
  exact fa.trans fb.symm

/-- Linear logarithm near 1: `(1 + m)^x ≡ 1 + x*m [MOD m^2]`. -/
theorem near_one (x m : ℕ) : (1 + m) ^ x ≡ 1 + x * m [MOD m * m] := by
  cases x with
  | zero => simp [Nat.ModEq]
  | succ k => simpa using binlinear 1 1 m k

end DensityBarriers
