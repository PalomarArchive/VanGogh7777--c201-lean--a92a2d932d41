/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module
public import NativeDynkinNoise
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace ContDiff
namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

namespace Circle
variable {d : ℕ} {p : State d} {D : Fields p} {s : NativeCurrentSign} {X : Field Ω (Fin d)}
abbrev Dir (d : ℕ) := Fin d × Bool


def w (p : State d) (i : Fin d) := 2 * Real.pi / p i

theorem wp (D : Fields p) (i : Fin d) : 0 < w p i :=
  div_pos (by positivity) (D.pp i)

def z (p : State d) (i : Fin d) (x : State d) := w p i * x i

def y (p : State d) (a : Dir d) (x : State d) :=
  (if a.2 then Real.sin (z p a.1 x) else Real.cos (z p a.1 x)) / w p a.1
def tangent (p : State d) (a : Dir d) (x : State d) :=
  if a.2 then Real.cos (z p a.1 x) else -Real.sin (z p a.1 x)
def second (p : State d) (a : Dir d) (x : State d) :=
  -(if a.2 then Real.sin (z p a.1 x) else Real.cos (z p a.1 x)) * w p a.1

theorem py (p : State d) (a : Dir d) : ContDiff ℝ ∞ (y p a) := by
  unfold y z
  rcases a with ⟨i,_|_⟩ <;> simp <;> fun_prop

theorem pt (p : State d) (a : Dir d) : ContDiff ℝ ∞ (tangent p a) := by
  unfold tangent z
  rcases a with ⟨i,_|_⟩ <;> simp <;> fun_prop

theorem per (D : Fields p) (a : Dir d) (x : State d) (m : Fin d → ℤ) :
    y p a (x + nativeRectPeriod p m) = y p a x := by
  have e : z p a.1 (x + nativeRectPeriod p m) = z p a.1 x + m a.1 * (2 * Real.pi) := by
    simp only [z,w,nativeRectPeriod,Pi.add_apply]
    have h := D.pp a.1
    field_simp
  simp only [y,e,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]

theorem py₁ (D : Fields p) (a : Dir d) (i : Fin d) :
    partialAt i (y p a) = fun x => if a.1 = i then tangent p a x else 0 := by
  funext x
  have h := wp D a.1
  have dz := (hasFDerivAt_apply (𝕜:=ℝ) a.1 x).const_mul (w p a.1)
  unfold partialAt y tangent z
  by_cases q : a.2 = true
  · simp only [div_eq_mul_inv,q,ite_true,(dz.sin.mul_const (w p a.1)⁻¹).fderiv]
    simp [Pi.single_apply,eq_comm]
    split <;> field_simp
  · simp only [q,Bool.false_eq_true,ite_false]
    rw [show (fun x : State d => Real.cos (w p a.1 * x a.1) / w p a.1) = (fun x => Real.cos (w p a.1 * x a.1) * (w p a.1)⁻¹) from funext fun _ => div_eq_mul_inv _ _,(dz.cos.mul_const (w p a.1)⁻¹).fderiv]
    simp [Pi.single_apply,eq_comm]
    split <;> field_simp

theorem pt₁ (p : State d) (a : Dir d) (i : Fin d) :
    partialAt i (tangent p a) = fun x => if a.1 = i then second p a x else 0 := by
  funext x
  have dz := (hasFDerivAt_apply (𝕜:=ℝ) a.1 x).const_mul (w p a.1)
  unfold partialAt tangent second z
  by_cases q : a.2 = true
  · simp only [q,ite_true,dz.cos.fderiv]
    simp [Pi.single_apply,eq_comm]
  · simp only [q,Bool.false_eq_true,ite_false]
    erw [dz.sin.neg.fderiv]
    simp [Pi.single_apply,eq_comm]
    split <;> ring

def drift (D : Fields p) (s : NativeCurrentSign) (a : Dir d) (x : State d) :=
  tangent p a x * D.drift s x a.1 + second p a x * D.M x a.1 a.1

def tensor (D : Fields p) (a b : Dir d) (x : State d) :=
  tangent p a x * tangent p b x * D.M x a.1 b.1

theorem gen_y (D : Fields p) (s : NativeCurrentSign) (a : Dir d) (x : State d) :
    generator D.ρ D.M D.v s (y p a) x = drift D s a x := by
  rw [gen_expand _ _ D.rp D.rc D.mc ((py p a).of_le (by simp))]
  have e (j : Fin d) : partialAt j (y p a) =
      if a.1 = j then tangent p a else (fun _ => 0) := by rw [py₁ D]; split <;> simp_all
  have e₂ (i j : Fin d) : partialAt i (partialAt j (y p a)) x =
      if a.1 = j then (if a.1 = i then second p a x else 0) else 0 := by
    rw [e]
    split
    · rw [pt₁]
    · simp [partialAt]
  simp_rw [e₂,py₁ D]
  simp [mul_ite,drift,Fields.drift]
  ring
end Circle
end Bridge
end C201.AppendixB.Path
