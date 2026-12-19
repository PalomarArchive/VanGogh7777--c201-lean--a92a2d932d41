/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module
public import NativeDynkinWindow

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace
namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : ProbabilityMeasure Ω}
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {p : State d} {D : Fields p}

structure Bilateral (Ω : Type*) [MeasurableSpace Ω] (d : ℕ) where
  X : ℝ → Ω → State d
  meas : ∀ t, Measurable (X t)
  cont : ∀ ω, Continuous (X · ω)

namespace Bilateral

variable (Z : Bilateral Ω d)
def ray (a : ℝ) : Field Ω (Fin d) := fun t => Z.X (a + (t:ℝ))
def backward : Bilateral Ω d where
  X := fun t => Z.X (-t)
  meas _ := Z.meas _
  cont ω := (Z.cont ω).comp continuous_neg

def seg (p : State d) (a : ℝ) (ω : Ω) : TorusLiftedTrajectory p :=
  (liftedPathTorusQuotient p (Z.X a ω),
   ⟨⟨fun t => Z.X (a + (t:ℝ)) ω - Z.X a ω,
    ((Z.cont ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const⟩,
      by change Z.X (a + ↑(0:ℝ≥0)) ω - Z.X a ω = 0; simp⟩)

theorem measurable_seg (p : State d) (a : ℝ) : Measurable (Z.seg p a) := by
  have e : torusLiftedTrajectoryMeasurableSpace p = Prod.instMeasurableSpace := by
    exact (@BorelSpace.measurable_eq _ _ Prod.instMeasurableSpace inferInstance).symm
  rw [e]
  unfold seg
  apply Measurable.prodMk
  · exact (continuous_liftedPathTorusQuotient p).measurable.comp (Z.meas _)
  · apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (Z.meas _).sub (Z.meas _)

theorem shift_seg (p : State d) (a : ℝ≥0) :
    torusTrajectoryShift p a ∘ Z.seg p 0 = Z.seg p a := by
  funext ω
  apply Prod.ext
  · simp [torusTrajectoryShift,torusTrajectoryPosition,seg,map_sub]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    simp [torusTrajectoryShift,seg]

theorem bind (p : State d) (μ : Measure Ω) (h : ℝ≥0) :
    NativeWeakTrajectoryWindowBinding p μ (Z.seg p 0) h (onWindow h (Z.ray 0)) := by
  refine ae_of_all _ fun ω => ⟨?_,fun t => ?_⟩
  · simp [onWindow,ray,closedWindowNNReal,seg]
    rfl
  · simp [onWindow,ray,closedWindowNNReal,seg,Real.coe_toNNReal _ t.property.1]
    rfl

theorem reverse_seg (p : State d) (h : ℝ≥0) :
    torusTrajectoryWindow p 0 h ∘ Z.backward.seg p 0 =
      reverseTorusLiftedPath p ∘ torusTrajectoryWindow p 0 h ∘ Z.seg p (-(h:ℝ)) := by
  funext ω
  apply Prod.ext
  · simp [reverseTorusLiftedPath,reverseLiftedPath,torusTrajectoryWindow,torusTrajectoryPosition,
      backward,seg,map_sub]
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    simp [reverseTorusLiftedPath,reverseLiftedPath,torusTrajectoryWindow,backward,seg]
    congr 2
    ring
end Bilateral
end Bridge
end C201.AppendixB.Path
