module

public import FlagResolution.Samples
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Explicit equations for a four-dimensional exception -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window.Cross
open Module

variable (K : Type) [Field K]
abbrev Four (K : Type) := K × K × K × K
abbrev Family (K : Type) [Field K] := Sign → Submodule K (Four K)

def x : Four K →ₗ[K] K := LinearMap.fst _ _ _
def y : Four K →ₗ[K] K := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
def z : Four K →ₗ[K] K := (LinearMap.fst _ _ _).comp
  ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
def t : Four K →ₗ[K] K := (LinearMap.snd _ _ _).comp
  ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

open LinearMap in
def A : Family K
  | .low => ker (x K)
  | .mid => ker (x K) ⊓ ker (y K - z K)
  | .high => (ker (x K) ⊓ ker (y K - z K)) ⊓ ker (t K)

open LinearMap in
def B : Family K
  | .low => ker (y K)
  | .mid => ker (y K) ⊓ ker (t K)
  | .high => (ker (y K) ⊓ ker (t K)) ⊓ ker (x K - z K)

open LinearMap in
def C : Family K
  | .low => ker (z K)
  | .mid => ker (z K) ⊓ ker (t K - x K)
  | .high => (ker (z K) ⊓ ker (t K - x K)) ⊓ ker (x K - y K)

theorem four : finrank K (Four K) = 4 := by simp [Four,Module.finrank_prod]

variable {K}

def sectionAt (F : Family K) (h a : ℝ) : Submodule K (Four K) :=
  if a ≤ -2*h then ⊤ else if a ≤ -h then F .low else if a ≤ 0 then F .mid else
    if a ≤ h then F .high else ⊥

def lift (F : Family K) (a : F .high ≤ F .mid) (b : F .mid ≤ F .low)
    {h : ℝ} (p : 0 < h) : Flag K (Four K) where
  atCut := sectionAt F h
  full := ⟨-2*h,by simp [sectionAt]⟩
  empty := ⟨2*h,by unfold sectionAt; split_ifs <;> first | rfl | linarith⟩
  desc := by
    intro u v e
    unfold sectionAt
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | exact a | exact b | exact a.trans b | linarith
  left := by
    intro v
    by_cases l : v ≤ -2*h
    · exact ⟨v-1,by linarith,by simp only [sectionAt,ite_eq_left l,
        ite_eq_left (show v-1 ≤ -2*h by linarith)]⟩
    by_cases u : v ≤ -h
    · refine ⟨(v-2*h)/2,by linarith,?_⟩
      unfold sectionAt
      split_ifs <;> first | rfl | linarith
    by_cases m : v ≤ 0
    · refine ⟨(v-h)/2,by linarith,?_⟩
      unfold sectionAt
      split_ifs <;> first | rfl | linarith
    by_cases k : v ≤ h
    · refine ⟨v/2,by linarith,?_⟩
      unfold sectionAt
      split_ifs <;> first | rfl | linarith
    refine ⟨(v+h)/2,by linarith,?_⟩
    unfold sectionAt
    split_ifs <;> first | rfl | linarith

theorem section_eq (F : Family K) {h : ℝ} (p : 0 < h) (j : Sign) :
    sectionAt F h (pt h j) = F j := by
  cases j <;> unfold pt sectionAt <;> split_ifs <;> first | rfl | linarith

def witness (K : Type) [Field K] {h : ℝ} (p : 0 < h) : Draw where
  K := K
  V := Four K
  pos := by rw [four]; decide
  A := lift (A K) (by exact inf_le_left) (by exact inf_le_left) p
  B := lift (B K) (by exact inf_le_left) (by exact inf_le_left) p
  C := lift (C K) (by exact inf_le_left) (by exact inf_le_left) p

end FlagResolution.Window.Cross
