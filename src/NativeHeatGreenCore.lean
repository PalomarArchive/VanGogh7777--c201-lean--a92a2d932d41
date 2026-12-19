/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import Lean
public import Init.Grind.Ring

@[expose] public section

/-! # Exact finite-coordinate Green algebra for the signed heat generator
This is the algebraic part of the periodic torus Green identity. The
integration-by-parts boundary and derivative rules are separate named
inputs; neither native heat evolutions nor their adjointness are assumed. -/

namespace C201.AppendixB.Path

/-- A coordinate sum in the fixed native dimension. -/
def coordinateTotal {R : Type} [Lean.Grind.CommRing R] (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => coordinateTotal k f + f k

/-- A finite coordinate total distributes over addition. -/
theorem coordinateTotal_add {R : Type} [Lean.Grind.CommRing R] (n : Nat) (f g : Nat → R) :
    coordinateTotal n (fun i => f i + g i) = coordinateTotal n f + coordinateTotal n g := by
  induction n with
  | zero =>
    simp only [coordinateTotal]
    grind
  | succ n h =>
    simp only [coordinateTotal, h]
    grind

/-- A constant test value can be taken through the whole coordinate sum. -/
theorem coordinateTotal_mul {R : Type} [Lean.Grind.CommRing R] (n : Nat) (a : R) (f : Nat → R) :
    coordinateTotal n (fun i => a * f i) = a * coordinateTotal n f := by
  induction n with
  | zero =>
    simp only [coordinateTotal]
    grind
  | succ n h =>
    simp only [coordinateTotal, h]
    grind

/-- Genuine finite tensor sums may be transposed without assumptions on
the entries or their mixed signs. -/
theorem coordinateTotal_swap {R : Type} [Lean.Grind.CommRing R]
    (m n : Nat) (F : Nat → Nat → R) :
    coordinateTotal m (fun i => coordinateTotal n (F i)) =
      coordinateTotal n (fun j => coordinateTotal m (fun i => F i j)) := by
  induction m with
  | zero =>
    have h : coordinateTotal n (fun _ => (0:R)) = 0 := by
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [coordinateTotal, ih]
        grind
    simp only [coordinateTotal]
    exact h.symm
  | succ m ih =>
    change coordinateTotal m (fun i => coordinateTotal n (F i)) + coordinateTotal n (F m) =
      coordinateTotal n (fun j => coordinateTotal m (fun i => F i j) + F m j)
    rw [coordinateTotal_add, ih]

/-- The symmetric diffusion energy of the physical finite tensor. -/
def nativeGreenEnergy {R : Type} [Lean.Grind.CommRing R]
    (d : Nat) (M : Nat → Nat → R) (f g : Nat → R) : R :=
  coordinateTotal d (fun i => coordinateTotal d (fun j => f i * M i j * g j))

/-- The native diffusion form is symmetric, including fully nondiagonal
mobility; the result does not presume simultaneous diagonalization. -/
theorem nativeGreen_energy_symm {R : Type} [Lean.Grind.CommRing R]
    (d : Nat) (M : Nat → Nat → R) (f g : Nat → R)
    (sym : ∀ i j, M i j = M j i) :
    nativeGreenEnergy d M f g = nativeGreenEnergy d M g f := by
  unfold nativeGreenEnergy
  rw [coordinateTotal_swap]
  congr 1
  funext i
  congr 1
  funext j
  rw [sym j i]
  grind

/-- The actual coordinate divergence of a weighted product of two test
functions, with the derivative of the current flux kept explicitly. -/
def nativeFluxProductDerivative {R : Type} [Lean.Grind.CommRing R]
    (d : Nat) (J DJ F G : Nat → R) (f g : R) : R :=
  coordinateTotal d (fun i => DJ i * f * g + J i * F i * g + J i * f * G i)

/-- Pointwise divergence cancellation for the stationary flux J=ρv.
What remains is exactly the two cross derivative pairings, with opposite
signs after the periodic boundary integral is taken. -/
theorem solenoidal_flux_product {R : Type} [Lean.Grind.CommRing R]
    (d : Nat) (J DJ F G : Nat → R) (f g : R)
    (stationary : coordinateTotal d DJ = 0) :
    nativeFluxProductDerivative d J DJ F G f g =
      f * coordinateTotal d (fun i => J i * G i) +
      g * coordinateTotal d (fun i => J i * F i) := by
  unfold nativeFluxProductDerivative
  have eq : (fun i => DJ i * f * g + J i * F i * g + J i * f * G i) =
      fun i => (f*g)*DJ i + g*(J i*F i) + f*(J i*G i) := by
    funext i
    grind
  rw [eq, coordinateTotal_add, coordinateTotal_add, coordinateTotal_mul, coordinateTotal_mul,
    coordinateTotal_mul, stationary]
  grind

/-- Periodicity plus the product derivative forces the weighted current
pairing to be skew, with linearity required only for the two native terms. -/
theorem green_flux_skew_from_periodic {X R : Type} [Lean.Grind.CommRing R]
    (read : (X → R) → R) (first second divergence : X → R)
    (point : ∀ x, divergence x = first x + second x)
    (noBoundary : read divergence = 0)
    (add : read (fun x => first x + second x) = read first + read second) :
    read first = -read second := by
  have e : divergence = fun x => first x + second x := funext point
  rw [e, add] at noBoundary
  grind

/-- The two signed physical generators are adjoints once the native
Green energy is symmetric and the stationary flux pairing is skew.
The claimed heat-semigroup adjoint is not a hypothesis. -/
theorem signed_generator_green {R : Type} [Lean.Grind.CommRing R]
    (Lfg Lgf Jfg Jgf : R) (symmetric : Lfg = Lgf) (skew : Jfg = -Jgf) :
    Lfg + Jfg = Lgf - Jgf := by
  grind

/-- The two terms of the signed forward/backward heat derivative cancel
under the native generator Green pairing. -/
theorem signed_heat_pairing_derivative {R : Type} [Lean.Grind.CommRing R]
    (plusTerm minusTerm : R) (green : plusTerm = minusTerm) :
    plusTerm + (-minusTerm) = 0 := by
  grind

end C201.AppendixB.Path
