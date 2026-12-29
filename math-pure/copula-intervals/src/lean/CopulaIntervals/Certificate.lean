module

public import CopulaIntervals.Boards
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace OrderFiftyFour
open Prefix

def massless (f : Grid ℝ) (a b c d : ℕ) : Prop :=
  f a c+f b d-f a d-f b c = 0

theorem contained {f : Grid ℝ} (h : RealCopula 54 f)
    {a b c d i j k l : ℕ} (r : i ≤ a ∧ a ≤ b ∧ b ≤ j ∧ j ≤ 54)
    (s : k ≤ c ∧ c ≤ d ∧ d ≤ l ∧ l ≤ 54)
    (e : massless f i j k l) : massless f a b c d := by
  obtain ⟨ia,ab,bj,jh⟩ := r
  obtain ⟨kc,cd,dl,lh⟩ := s
  unfold massless at e ⊢
  have row := h.2 a b c d ab (by omega) cd (by omega)
  have top := h.2 i a k l ia (by omega) (by omega) lh
  have bottom := h.2 b j k l bj jh (by omega) lh
  have left := h.2 a b k c ab (by omega) kc (by omega)
  have right := h.2 a b d l ab (by omega) dl lh
  linarith

theorem pinned {f : Grid ℝ} (h : Within 54 low high f)
    (i j v : ℕ) (p : i ≤ 54 ∧ j ≤ 54 ∧ low i j = v ∧ high i j = v) : f i j = v := by
  have a := h i j p.1 p.2.1
  rw [p.2.2.1,p.2.2.2] at a
  exact_mod_cast le_antisymm a.2 a.1

/- Two ways to sign exactly the same twenty-four empty rectangles. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem hidden_halves {f : Grid ℝ} (h : RealCopula 54 f) (q : Within 54 low high f) :
    2*(f 8 41+f 13 32-f 49 10) = 1 ∧ 2*(f 8 48+f 22 32-f 38 21) = 1 := by
  have h1z1 := pinned q 1 1 0 (by decide +kernel)
  have h1z4 := pinned q 1 4 1 (by decide +kernel)
  have h2z5 := pinned q 2 5 1 (by decide +kernel)
  have h2z26 := pinned q 2 26 2 (by decide +kernel)
  have h3z39 := pinned q 3 39 2 (by decide +kernel)
  have h3z41 := pinned q 3 41 3 (by decide +kernel)
  have h4z38 := pinned q 4 38 2 (by decide +kernel)
  have h4z47 := pinned q 4 47 3 (by decide +kernel)
  have h4z49 := pinned q 4 49 4 (by decide +kernel)
  have h5z5 := pinned q 5 5 1 (by decide +kernel)
  have h5z50 := pinned q 5 50 5 (by decide +kernel)
  have h6z1 := pinned q 6 1 0 (by decide +kernel)
  have h6z51 := pinned q 6 51 6 (by decide +kernel)
  have h7z3 := pinned q 7 3 1 (by decide +kernel)
  have h7z48 := pinned q 7 48 4 (by decide +kernel)
  have h8z1 := pinned q 8 1 1 (by decide +kernel)
  have h8z7 := pinned q 8 7 3 (by decide +kernel)
  have h8z51 := pinned q 8 51 7 (by decide +kernel)
  have h9z5 := pinned q 9 5 3 (by decide +kernel)
  have h9z40 := pinned q 9 40 5 (by decide +kernel)
  have h9z50 := pinned q 9 50 7 (by decide +kernel)
  have h11z28 := pinned q 11 28 4 (by decide +kernel)
  have h11z30 := pinned q 11 30 5 (by decide +kernel)
  have h12z32 := pinned q 12 32 5 (by decide +kernel)
  have h12z34 := pinned q 12 34 6 (by decide +kernel)
  have h13z27 := pinned q 13 27 4 (by decide +kernel)
  have h13z28 := pinned q 13 28 4 (by decide +kernel)
  have h13z33 := pinned q 13 33 6 (by decide +kernel)
  have h13z35 := pinned q 13 35 7 (by decide +kernel)
  have h14z5 := pinned q 14 5 3 (by decide +kernel)
  have h14z6 := pinned q 14 6 3 (by decide +kernel)
  have h14z26 := pinned q 14 26 4 (by decide +kernel)
  have h14z29 := pinned q 14 29 5 (by decide +kernel)
  have h14z36 := pinned q 14 36 8 (by decide +kernel)
  have h15z7 := pinned q 15 7 4 (by decide +kernel)
  have h15z32 := pinned q 15 32 6 (by decide +kernel)
  have h16z6 := pinned q 16 6 4 (by decide +kernel)
  have h16z36 := pinned q 16 36 9 (by decide +kernel)
  have h17z27 := pinned q 17 27 6 (by decide +kernel)
  have h17z35 := pinned q 17 35 9 (by decide +kernel)
  have h19z38 := pinned q 19 38 14 (by decide +kernel)
  have h19z41 := pinned q 19 41 15 (by decide +kernel)
  have h19z49 := pinned q 19 49 16 (by decide +kernel)
  have h20z41 := pinned q 20 41 15 (by decide +kernel)
  have h20z43 := pinned q 20 43 16 (by decide +kernel)
  have h21z32 := pinned q 21 32 9 (by decide +kernel)
  have h21z44 := pinned q 21 44 17 (by decide +kernel)
  have h22z33 := pinned q 22 33 10 (by decide +kernel)
  have h22z42 := pinned q 22 42 16 (by decide +kernel)
  have h23z32 := pinned q 23 32 10 (by decide +kernel)
  have h23z34 := pinned q 23 34 11 (by decide +kernel)
  have h23z40 := pinned q 23 40 16 (by decide +kernel)
  have h23z44 := pinned q 23 44 18 (by decide +kernel)
  have h24z39 := pinned q 24 39 16 (by decide +kernel)
  have h24z41 := pinned q 24 41 17 (by decide +kernel)
  have h26z28 := pinned q 26 28 7 (by decide +kernel)
  have h26z41 := pinned q 26 41 19 (by decide +kernel)
  have h26z43 := pinned q 26 43 20 (by decide +kernel)
  have h26z45 := pinned q 26 45 22 (by decide +kernel)
  have h27z9 := pinned q 27 9 6 (by decide +kernel)
  have h27z10 := pinned q 27 10 6 (by decide +kernel)
  have h27z12 := pinned q 27 12 7 (by decide +kernel)
  have h27z20 := pinned q 27 20 7 (by decide +kernel)
  have h28z20 := pinned q 28 20 7 (by decide +kernel)
  have h28z22 := pinned q 28 22 8 (by decide +kernel)
  have h29z1 := pinned q 29 1 1 (by decide +kernel)
  have h29z2 := pinned q 29 2 1 (by decide +kernel)
  have h29z4 := pinned q 29 4 2 (by decide +kernel)
  have h29z11 := pinned q 29 11 7 (by decide +kernel)
  have h29z23 := pinned q 29 23 9 (by decide +kernel)
  have h30z3 := pinned q 30 3 2 (by decide +kernel)
  have h30z21 := pinned q 30 21 8 (by decide +kernel)
  have h31z2 := pinned q 31 2 2 (by decide +kernel)
  have h31z23 := pinned q 31 23 10 (by decide +kernel)
  have h32z9 := pinned q 32 9 8 (by decide +kernel)
  have h32z20 := pinned q 32 20 9 (by decide +kernel)
  have h34z14 := pinned q 34 14 10 (by decide +kernel)
  have h34z16 := pinned q 34 16 11 (by decide +kernel)
  have h35z17 := pinned q 35 17 11 (by decide +kernel)
  have h35z20 := pinned q 35 20 12 (by decide +kernel)
  have h36z13 := pinned q 36 13 10 (by decide +kernel)
  have h36z25 := pinned q 36 25 16 (by decide +kernel)
  have h37z15 := pinned q 37 15 11 (by decide +kernel)
  have h37z21 := pinned q 37 21 13 (by decide +kernel)
  have h38z13 := pinned q 38 13 11 (by decide +kernel)
  have h38z14 := pinned q 38 14 11 (by decide +kernel)
  have h38z19 := pinned q 38 19 13 (by decide +kernel)
  have h38z25 := pinned q 38 25 17 (by decide +kernel)
  have h39z20 := pinned q 39 20 14 (by decide +kernel)
  have h39z22 := pinned q 39 22 15 (by decide +kernel)
  have h41z17 := pinned q 41 17 13 (by decide +kernel)
  have h41z18 := pinned q 41 18 13 (by decide +kernel)
  have h41z20 := pinned q 41 20 14 (by decide +kernel)
  have h41z29 := pinned q 41 29 22 (by decide +kernel)
  have h41z46 := pinned q 41 46 37 (by decide +kernel)
  have h42z19 := pinned q 42 19 14 (by decide +kernel)
  have h42z42 := pinned q 42 42 34 (by decide +kernel)
  have h43z18 := pinned q 43 18 14 (by decide +kernel)
  have h43z46 := pinned q 43 46 38 (by decide +kernel)
  have h44z28 := pinned q 44 28 23 (by decide +kernel)
  have h44z30 := pinned q 44 30 24 (by decide +kernel)
  have h44z45 := pinned q 44 45 38 (by decide +kernel)
  have h47z14 := pinned q 47 14 11 (by decide +kernel)
  have h47z52 := pinned q 47 52 47 (by decide +kernel)
  have h48z10 := pinned q 48 10 9 (by decide +kernel)
  have h48z15 := pinned q 48 15 12 (by decide +kernel)
  have h48z53 := pinned q 48 53 48 (by decide +kernel)
  have h49z11 := pinned q 49 11 10 (by decide +kernel)
  have h49z48 := pinned q 49 48 44 (by decide +kernel)
  have h50z10 := pinned q 50 10 10 (by decide +kernel)
  have h50z12 := pinned q 50 12 11 (by decide +kernel)
  have h50z53 := pinned q 50 53 49 (by decide +kernel)
  have h51z14 := pinned q 51 14 13 (by decide +kernel)
  have h51z16 := pinned q 51 16 14 (by decide +kernel)
  have h51z47 := pinned q 51 47 45 (by decide +kernel)
  have h51z49 := pinned q 51 49 46 (by decide +kernel)
  have h52z14 := pinned q 52 14 14 (by decide +kernel)
  have h52z49 := pinned q 52 49 47 (by decide +kernel)
  have h52z52 := pinned q 52 52 50 (by decide +kernel)
  have e1 : massless f 7 8 1 48 :=
    contained (i:=6) (j:=8) (k:=1) (l:=51) h (by decide) (by decide) (by
      unfold massless; rw [h6z1,h8z51,h6z51,h8z1]; norm_num)
  have e2 : massless f 7 29 1 3 :=
    contained (i:=1) (j:=29) (k:=1) (l:=4) h (by decide) (by decide) (by
      unfold massless; rw [h1z1,h29z4,h1z4,h29z1]; norm_num)
  have e3 : massless f 8 9 5 40 :=
    contained (i:=5) (j:=9) (k:=5) (l:=50) h (by decide) (by decide) (by
      unfold massless; rw [h5z5,h9z50,h5z50,h9z5]; norm_num)
  have e4 : massless f 8 14 5 7 :=
    contained (i:=2) (j:=14) (k:=5) (l:=26) h (by decide) (by decide) (by
      unfold massless; rw [h2z5,h14z26,h2z26,h14z5]; norm_num)
  have e5 : massless f 8 19 41 49 :=
    contained (i:=4) (j:=19) (k:=38) (l:=49) h (by decide) (by decide) (by
      unfold massless; rw [h4z38,h19z49,h4z49,h19z38]; norm_num)
  have e6 : massless f 8 22 40 41 :=
    contained (i:=3) (j:=24) (k:=39) (l:=41) h (by decide) (by decide) (by
      unfold massless; rw [h3z39,h24z41,h3z41,h24z39]; norm_num)
  have e7 : massless f 8 48 48 49 :=
    contained (i:=4) (j:=51) (k:=47) (l:=49) h (by decide) (by decide) (by
      unfold massless; rw [h4z47,h51z49,h4z49,h51z47]; norm_num)
  have e8 : massless f 13 15 28 32 :=
    contained (i:=13) (j:=17) (k:=27) (l:=35) h (by decide) (by decide) (by
      unfold massless; rw [h13z27,h17z35,h13z35,h17z27]; norm_num)
  have e9 : massless f 13 22 32 33 :=
    contained (i:=12) (j:=23) (k:=32) (l:=34) h (by decide) (by decide) (by
      unfold massless; rw [h12z32,h23z34,h12z34,h23z32]; norm_num)
  have e10 : massless f 14 15 7 29 :=
    contained (i:=14) (j:=16) (k:=6) (l:=36) h (by decide) (by decide) (by
      unfold massless; rw [h14z6,h16z36,h14z36,h16z6]; norm_num)
  have e11 : massless f 15 42 28 29 :=
    contained (i:=11) (j:=44) (k:=28) (l:=30) h (by decide) (by decide) (by
      unfold massless; rw [h11z28,h44z30,h11z30,h44z28]; norm_num)
  have e12 : massless f 22 23 32 40 :=
    contained (i:=21) (j:=23) (k:=32) (l:=44) h (by decide) (by decide) (by
      unfold massless; rw [h21z32,h23z44,h21z44,h23z32]; norm_num)
  have e13 : massless f 22 26 41 42 :=
    contained (i:=20) (j:=26) (k:=41) (l:=43) h (by decide) (by decide) (by
      unfold massless; rw [h20z41,h26z43,h20z43,h26z41]; norm_num)
  have e14 : massless f 26 42 28 42 :=
    contained (i:=26) (j:=44) (k:=28) (l:=45) h (by decide) (by decide) (by
      unfold massless; rw [h26z28,h44z45,h26z45,h44z28]; norm_num)
  have e15 : massless f 27 29 11 20 :=
    contained (i:=27) (j:=32) (k:=9) (l:=20) h (by decide) (by decide) (by
      unfold massless; rw [h27z9,h32z20,h27z20,h32z9]; norm_num)
  have e16 : massless f 27 49 10 11 :=
    contained (i:=27) (j:=50) (k:=10) (l:=12) h (by decide) (by decide) (by
      unfold massless; rw [h27z10,h50z12,h27z12,h50z10]; norm_num)
  have e17 : massless f 29 30 3 21 :=
    contained (i:=29) (j:=31) (k:=2) (l:=23) h (by decide) (by decide) (by
      unfold massless; rw [h29z2,h31z23,h29z23,h31z2]; norm_num)
  have e18 : massless f 29 38 20 21 :=
    contained (i:=28) (j:=39) (k:=20) (l:=22) h (by decide) (by decide) (by
      unfold massless; rw [h28z20,h39z22,h28z22,h39z20]; norm_num)
  have e19 : massless f 37 38 14 21 :=
    contained (i:=36) (j:=38) (k:=13) (l:=25) h (by decide) (by decide) (by
      unfold massless; rw [h36z13,h38z25,h36z25,h38z13]; norm_num)
  have e20 : massless f 37 48 14 15 :=
    contained (i:=34) (j:=51) (k:=14) (l:=16) h (by decide) (by decide) (by
      unfold massless; rw [h34z14,h51z16,h34z16,h51z14]; norm_num)
  have e21 : massless f 38 41 19 20 :=
    contained (i:=35) (j:=41) (k:=17) (l:=20) h (by decide) (by decide) (by
      unfold massless; rw [h35z17,h41z20,h35z20,h41z17]; norm_num)
  have e22 : massless f 41 42 19 29 :=
    contained (i:=41) (j:=43) (k:=18) (l:=46) h (by decide) (by decide) (by
      unfold massless; rw [h41z18,h43z46,h41z46,h43z18]; norm_num)
  have e23 : massless f 48 49 10 48 :=
    contained (i:=48) (j:=50) (k:=10) (l:=53) h (by decide) (by decide) (by
      unfold massless; rw [h48z10,h50z53,h48z53,h50z10]; norm_num)
  have e24 : massless f 48 52 14 49 :=
    contained (i:=47) (j:=52) (k:=14) (l:=52) h (by decide) (by decide) (by
      unfold massless; rw [h47z14,h52z52,h47z52,h52z14]; norm_num)
  unfold massless at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
  rw [h7z48,h8z1] at e1
  rw [h7z3,h29z1] at e2
  rw [h9z40,h9z5] at e3
  rw [h8z7,h14z5] at e4
  rw [h19z49,h19z41] at e5
  rw [h13z28,h15z32] at e8
  rw [h22z33,h13z33] at e9
  rw [h14z29,h15z7] at e10
  rw [h23z40,h23z32] at e12
  rw [h22z42,h26z41] at e13
  rw [h26z28,h42z42] at e14
  rw [h27z20,h29z11] at e15
  rw [h27z10,h49z11] at e16
  rw [h30z21,h30z3] at e17
  rw [h37z21,h38z14] at e19
  rw [h48z15,h37z15] at e20
  rw [h38z19,h41z20] at e21
  rw [h41z29,h42z19] at e22
  rw [h48z10,h49z48] at e23
  rw [h52z49,h52z14] at e24
  constructor
  · linear_combination e1 - e2 - e3 + e4 + e5 - e6 - e7 - e8
      + e9 - e10 - e11 + e12 + e13 + e14 + e15 + e16
      + e17 - e18 + e19 - e20 + e21 + e22 + e23 - e24
  · linear_combination e1 - e2 - e3 + e4 - e5 - e6 + e7 - e8
      - e9 - e10 - e11 + e12 + e13 + e14 + e15 + e16
      + e17 - e18 - e19 + e20 + e21 + e22 - e23 + e24

end OrderFiftyFour
