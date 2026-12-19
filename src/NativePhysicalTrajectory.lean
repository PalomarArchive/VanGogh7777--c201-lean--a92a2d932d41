/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module
public import C201PhysicalModel
public import NativeSmoothDynkin
public import NativeUpperCellMidpointMarkov
public import NativeTorusWindowFrontier
@[expose] public section
noncomputable section
open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate
namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval
namespace Actual

def vec (x : CoverPt) : Fin 3 → ℝ := ![x.1 0,x.1 1,x.2]
theorem vc : Continuous vec := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [vec] <;> fun_prop
theorem vadd (x y : CoverPt) : vec (x+y) = vec x + vec y := by
  ext i
  fin_cases i <;> rfl
theorem vz : vec 0 = 0 := by ext i; fin_cases i <;> rfl

def dec (q : LiftedPathTorus p) : Pt := ((q 0,q 1),q 2)
theorem dc : Continuous dec :=
  ((continuous_apply (0:Fin 3)).prodMk (continuous_apply (1:Fin 3))).prodMk (continuous_apply 2)
theorem dinj : Function.Injective dec := by
  intro x y h
  have a : x 0 = y 0 := congrArg (fun z : Pt => z.1.1) h
  have b : x 1 = y 1 := congrArg (fun z : Pt => z.1.2) h
  have c : x 2 = y 2 := congrArg (fun z : Pt => z.2) h
  ext i
  fin_cases i
  · exact a
  · exact b
  · exact c

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

theorem mc (x : World ι) : Continuous (move R · x) :=
  (disp_cont R).comp (f:=fun t => (τ R t x,x)) ((τ_cont R x).prodMk continuous_const)

def traj (x : World ι) : TorusLiftedTrajectory p :=
  (liftedPathTorusQuotient p (vec (reprPt (origin x))),
    ⟨⟨fun t => vec (move R t x),vc.comp (mc R x)⟩,
    by change vec (move R 0 x) = 0; rw [move_zero,vz]⟩)

theorem tm : Measurable (traj R) := by
  have e : torusLiftedTrajectoryMeasurableSpace p = Prod.instMeasurableSpace := by
    exact (@BorelSpace.measurable_eq _ _ Prod.instMeasurableSpace inferInstance).symm
  rw [e]
  unfold traj
  refine Measurable.prodMk ((continuous_liftedPathTorusQuotient p).measurable.comp
    (vc.measurable.comp (repr_meas.comp origin_law.measurable))) ?_
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact vc.measurable.comp ((move_ad R t).mono ((filtration R).le _) le_rfl)

theorem position (t : ℝ≥0) (x : World ι) :
    torusTrajectoryPosition p t (traj R x) = liftedPathTorusQuotient p (vec (X R t x)) := by
  rw [X,vadd,map_add]
  rfl
theorem proj_position (t : ℝ≥0) (x : World ι) :
    dec (torusTrajectoryPosition p t (traj R x)) = location R t x := by
  rw [position]
  exact X_proj R t x

theorem shift (t : ℝ≥0) :
    torusTrajectoryShift p t ∘ traj R = traj R ∘ process R t := by
  funext x
  refine Prod.ext ?_ (Subtype.ext (ContinuousMap.ext (fun u => ?_)))
  · apply dinj
    exact (proj_position R t x).trans (project_repr _).symm
  · change vec (move R (t+u) x) - vec (move R t x) = vec (move R u (process R t x))
    rw [move_cocycle,vadd,add_sub_cancel_left]

def law := R.ν.map (traj R)

theorem stat (h : ∀ t, MeasurePreserving (process R t) R.ν R.ν) :
    TorusLiftedStationary p (law R) := by
  intro t
  rw [law,Measure.map_map (continuous_torusTrajectoryShift p t).measurable (tm R),shift,
    ← Measure.map_map (tm R) (h t).measurable,(h t).map_eq]

end Actual
end C201.AppendixB.Selector.Common.Restart
