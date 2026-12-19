/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module
public import StationaryCellNoiseFrontier

/-! Move along m' + ε = m before taking any limit. The source measure stays fixed. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Function Set
open scoped NNReal BoundedContinuousFunction Topology ContDiff
namespace C201.AppendixB.StationaryExp


private theorem bindFixedLag {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure B} {η : Measure D} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Measure ℝ} [IsProbabilityMeasure E] {f : A → B} {g : D → A × ℝ}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g η (μ.prod E)) :
    MeasurePreserving ((Prod.map f id) ∘ g) η (ν.prod E) :=
  (hf.prod (MeasurePreserving.id E)).comp hg


variable (L : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ) {lo : ℝ}
    (lo_pos : 0 < lo) (dlo : ∀ x, lo ≤ d x)

def originalLagMap (b m eps : ℝ) (z : Draw) : TorusLiftedTrajectory (upperCellPeriod L) × ℝ :=
  (upperCellTimeChangedTrajectory L d lo_pos dlo (packLaggedBase L b m eps z).1, z.2.2.2.1)

variable (hd : (∫ y in 0..L, d (y : AddCircle L)) = L)
include hd in
theorem originalLagMap_preserves (b m eps : ℝ) :
    MeasurePreserving (originalLagMap L d lo_pos dlo b m eps) (originalDraw L d)
      ((nativeUpperCellTimeChangedTrajectoryLaw L d lo_pos dlo b m eps).prod (expMeasure 1)) := by
  let ρ : ℝ → ℝ := fun y => d (y : AddCircle L)
  let ρc : Continuous ρ := d.continuous.comp (AddCircle.continuous_mk' L)
  let I := PhysicalExp.initialLaw L ρ
  let E := expMeasure 1
  let ν := nativeUpperCellTimeChangedTrajectoryLaw L d lo_pos dlo b m eps
  let ξ := upperCellTimeChangedTrajectory L d lo_pos dlo
  have d0 (x : AddCircle L) : 0 ≤ d x := lo_pos.le.trans (dlo x)
  let : IsProbabilityMeasure I :=
    PhysicalExp.initialLaw_probability hL.out ρc (fun y => d0 (y : AddCircle L)) hd
  let : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure (by norm_num)
  have xi : @MeasurePreserving (UpperCellTrajectory L) (TorusLiftedTrajectory (upperCellPeriod L)) Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) ξ (upperCellClockSourceLaw L d b m eps) ν :=
    @MeasurePreserving.mk _ _ Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) _ _ _ (measurable_upperCellTimeChangedTrajectory L d lo_pos dlo) rfl
  let : @IsProbabilityMeasure (UpperCellTrajectory L) Prod.instMeasurableSpace (upperCellClockSourceLaw L d b m eps) :=
    upperCellClockSourceLaw_probability L d lo_pos dlo b m eps
  have all := @bindFixedLag (UpperCellTrajectory L) (TorusLiftedTrajectory (upperCellPeriod L)) Draw
    Prod.instMeasurableSpace (torusLiftedTrajectoryMeasurableSpace (upperCellPeriod L)) _
    (upperCellClockSourceLaw L d b m eps) ν (originalDraw L d)
    (upperCellClockSourceLaw_probability L d lo_pos dlo b m eps)
    (nativeUpperCellTimeChangedTrajectoryLaw_probability L d lo_pos dlo b m eps) E _
    ξ (packLaggedBase L b m eps) xi (packLaggedBase_preserves L b m eps d d0 hd)
  exact all

omit hL in
theorem fixedMean_path_continuous (m u : ℝ) (a c : Driver) :
    Continuous (fun e : ℝ => upperCellDriftedPath (Cell.drift (m-e) L u) (m-e) e (a,c)) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change Continuous (fun z : ℝ × ℝ≥0 =>
    (upperCellDriftedPath (Cell.drift (m-z.1) L u) (m-z.1) z.1 (a,c)).1 z.2 i)
  fin_cases i <;> simp only [upperCellDriftedPath_eval, Cell.drift, upperCellFactor, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] <;>
    fun_prop

include hd in
theorem stationaryCorrelation_fixedMean_continuous (m u : ℝ) (n : ℤ) :
    Continuous (fun e : ℝ => nativeStationaryCorrelation L d lo_pos dlo
      (Cell.drift (m-e) L u) (m-e) e n) := by
  let F (e : ℝ) := originalLagMap L d lo_pos dlo (Cell.drift (m-e) L u) (m-e) e
  let C := trajectoryCos L n
  let : IsProbabilityMeasure (PhysicalExp.initialLaw L (fun y => d (y : AddCircle L))) :=
    PhysicalExp.initialLaw_probability hL.out (d.continuous.comp (AddCircle.continuous_mk' L))
      (fun y => lo_pos.le.trans (dlo (y : AddCircle L))) hd
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let : IsProbabilityMeasure (originalDraw L d) := by unfold originalDraw; infer_instance
  have H (e : ℝ) := originalLagMap_preserves L d lo_pos dlo hd (Cell.drift (m-e) L u) (m-e) e
  have eQ (e : ℝ) : nativeStationaryCorrelation L d lo_pos dlo (Cell.drift (m-e) L u) (m-e) e n =
      ∫ z, C (F e z) ∂originalDraw L d := by
    unfold nativeStationaryCorrelation
    rw [← (H e).map_eq, integral_map (H e).aemeasurable]
    exact (measurable_trajectoryCos L n).aestronglyMeasurable
  simp_rw [eQ]
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun e => ((measurable_trajectoryCos L n).comp (H e).measurable).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    (integrable_const _) (ae_of_all _ fun z => ?_)
  have hpath : Continuous (fun e : ℝ => (F e z).1) :=
    (continuous_upperCellTimeChangedTrajectory L d lo_pos dlo).comp
      ((continuous_const (y := packStart L (z.1,z.2.1))).prodMk
        (fixedMean_path_continuous L m u z.2.2.2.2 z.2.2.1))
  have hi := continuous_trajectoryIncrementEval (upperCellPeriod L) hpath
    (continuous_const (y := z.2.2.2.1.toNNReal))
  exact Real.continuous_cos.comp (((continuous_apply (0 : Fin 2)).comp hi).const_mul (n:ℝ))

end C201.AppendixB.StationaryExp
