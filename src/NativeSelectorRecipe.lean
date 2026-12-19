/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module
public import NativeSelectorPhysicalMarginal
@[expose] public section
noncomputable section
open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff
namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι] [Nonempty ι]

abbrev Axis := Fin 2 ⊕ Unit
abbrev A3 := Matrix Axis Axis ℝ

structure Recipe (ι : Type) [Fintype ι] [Nonempty ι] where
  D : Cells ι Horizontal
  J : ι → CellVector
  σ : ι → Fin 2 → CellVector
  smooth : ∀ i, ContDiff ℝ ∞ (fun y => D.d i (quotient y))
  ell : ∀ i, (blockA σ i).PosDef
  k : ℕ
  p : Plane
  γ : ℝ
  hγ : 0 < γ

def reprPt (q : Pt) : CoverPt := (liftPoint q.1,((AddCircle.measurableEquivIco 1 0) q.2).1)
theorem repr_meas : Measurable reprPt := (measurable_liftPoint.comp measurable_fst).prodMk
  (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco _ _).measurable.comp measurable_snd))

@[simp] theorem project_repr (q : Pt) : projectPt (reprPt q) = q :=
  Prod.ext (quotient_lift q.1) ((AddCircle.measurableEquivIco _ 0).symm_apply_apply q.2)

namespace Recipe
variable (R : Recipe ι)

abbrev B := R.D.blend R.k
abbrev S := R.D.coefficients R.J R.σ quotient R.smooth R.ell R.k R.p R.hγ
abbrev ν := Cells.law R.D R.k R.p R.γ
abbrev π := Cells.rho R.D R.k R.p

def rate (s : SelectorCircle) (i : ι) : ℝ := (R.D.w R.p i:ℝ) * R.B.a i s
def A (s : SelectorCircle) : A3 := selectorBlock (mixedMatrix (R.rate s) (blockA R.σ)) R.γ
def b (s : SelectorCircle) : Axis → ℝ := selectorFlux (mixedFlux (R.rate s) R.J)
def M (q : Pt) : A3 := (R.π q)⁻¹ • R.A q.2
def v (q : Pt) : Axis → ℝ := (R.π q)⁻¹ • R.b q.2

theorem lift_rho (x : CoverPt) : R.S.density x = R.π (projectPt x) := by
  unfold SelectorData.density
  simp_rw [show ∀ i s, R.S.c i s = R.rate s i from
    R.D.coefficient_rate R.J R.σ quotient R.smooth R.ell R.k R.p R.hγ]
  rfl
theorem lift_M (x : CoverPt) : R.S.mobility x = R.M (projectPt x) := by
  unfold SelectorData.mobility
  rw [R.lift_rho]
  simp_rw [show ∀ i s, R.S.c i s = R.rate s i from
    R.D.coefficient_rate R.J R.σ quotient R.smooth R.ell R.k R.p R.hγ]
  rfl
theorem lift_v (x : CoverPt) : R.S.current x = R.v (projectPt x) := by
  unfold SelectorData.current
  rw [R.lift_rho]
  simp_rw [show ∀ i s, R.S.c i s = R.rate s i from
    R.D.coefficient_rate R.J R.σ quotient R.smooth R.ell R.k R.p R.hγ]
  rfl

theorem entropy_cont :
    Continuous (fun x => fluxCost (R.S.mobility x) (R.S.current x)) := by
  have hM : Continuous R.S.mobility :=
    continuous_pi fun i => continuous_pi fun j => (R.S.mobility_smooth i j).continuous
  have hi : Continuous fun x => (R.S.mobility x)⁻¹ := by
    simp_rw [Matrix.inv_def,Ring.inverse_eq_inv]
    exact (hM.matrix_det.inv₀ fun x => (R.S.mobility_posDef x).det_pos.ne').smul hM.matrix_adjugate
  have hv (i : Axis) := (continuous_apply i).comp R.S.current_smooth.continuous
  unfold fluxCost Matrix.mulVec dotProduct
  exact continuous_finsetSum _ fun i _ => (hv i).mul
    (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hi)).mul (hv j))

theorem actual_rate :
    (∫ x, fluxCost (R.M (origin x)) (R.v (origin x)) ∂R.ν) =
    ∫ z, R.S.density z * fluxCost (R.S.mobility z) (R.S.current z)
      ∂liftLaw.prod selectorIntervalHaar := by
  have h := R.entropy_cont.measurable.comp repr_meas
  simp only [Function.comp_def,R.lift_M,R.lift_v,project_repr] at h
  simpa only [R.lift_rho,R.lift_M,R.lift_v] using
    Cells.expectation R.D R.k R.p R.γ _ h

theorem actual_mean :
    (∫ x, R.M (origin x) (.inl 0) (.inl 0) ∂R.ν) =
    ∫ z, R.S.density z * R.S.mobility z (.inl 0) (.inl 0)
      ∂liftLaw.prod selectorIntervalHaar := by
  have h := (R.S.mobility_smooth (.inl 0) (.inl 0)).continuous.measurable.comp repr_meas
  simp only [Function.comp_def,R.lift_M,project_repr] at h
  simpa only [R.lift_rho,R.lift_M] using
    Cells.expectation R.D R.k R.p R.γ _ h

end Recipe
end C201.AppendixB.Selector.Common
