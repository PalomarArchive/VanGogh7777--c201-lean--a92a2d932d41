/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.UnitInterval

/-!
# C201 Appendix B: sharp dissipation price in clock units

The model uses stationary signed periodic generators and keeps the full
unwrapped increments. The selected declarations bind the fixed-duration
bounds, the measured harmonic correlation and the sharp price limit.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace C201.AppendixB

section IntervalScopes
open scoped unitInterval

/-! ## The normalized and physical path spaces -/

abbrev BasedRealPath (E : Type*) [TopologicalSpace E] [Zero E] :=
  {g : C(I, E) // g 0 = 0}

instance (E : Type*) [TopologicalSpace E] [Zero E] [SecondCountableTopology E] :
    SecondCountableTopology (BasedRealPath E) :=
  (Topology.IsInducing.subtypeVal
    (t := {g : C(I, E) | g 0 = 0})).secondCountableTopology

instance basedRealPathMeasurableSpace (E : Type*) [TopologicalSpace E] [Zero E] :
    MeasurableSpace (BasedRealPath E) := borel _

instance (E : Type*) [TopologicalSpace E] [Zero E] : BorelSpace (BasedRealPath E) :=
  ⟨rfl⟩

section PathCoordinates
variable {E T : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]

omit [IsTopologicalAddGroup E] in
theorem continuous_basedRealPath_eval {X : Type*} [TopologicalSpace X]
    {g : X → BasedRealPath E} {r : X → I} (hg : Continuous g) (hr : Continuous r) :
    Continuous fun x => (g x).1 (r x) :=
  continuous_eval.comp ((continuous_subtype_val.comp hg).prodMk hr)

end PathCoordinates

def midpointTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

def midpointPastTime (r : I) : I :=
  ⟨(1 - (r : ℝ)) / 2, by
    have hr₀ := r.2.1
    have hr₁ := r.2.2
    constructor <;> linarith⟩

def midpointFutureTime (r : I) : I :=
  ⟨(1 + (r : ℝ)) / 2, by
    have hr₀ := r.2.1
    have hr₁ := r.2.2
    constructor <;> linarith⟩

theorem continuous_midpointPastTime : Continuous midpointPastTime :=
  (continuous_const.sub continuous_subtype_val |>.div_const 2).subtype_mk _

theorem continuous_midpointFutureTime : Continuous midpointFutureTime :=
  (continuous_const.add continuous_subtype_val |>.div_const 2).subtype_mk _

@[simp] theorem midpointPastTime_zero : midpointPastTime 0 = midpointTime :=
  Subtype.ext (by change (1 - 0 : ℝ) / 2 = 1 / 2; norm_num)

@[simp] theorem midpointFutureTime_zero : midpointFutureTime 0 = midpointTime :=
  Subtype.ext (by change (1 + 0 : ℝ) / 2 = 1 / 2; norm_num)

section MidpointLegs
variable {E T : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]

def midpointLeg (t : C(I, I)) (ht₀ : t 0 = midpointTime)
    (g : BasedRealPath E) : BasedRealPath E :=
  ⟨⟨fun r => g.1 (t r) - g.1 midpointTime,
    (g.1.continuous.comp t.continuous).sub continuous_const⟩,
    by change g.1 (t 0) - g.1 midpointTime = 0; rw [ht₀, sub_self]⟩

def midpointPast (g : BasedRealPath E) : BasedRealPath E :=
  midpointLeg ⟨midpointPastTime, continuous_midpointPastTime⟩ midpointPastTime_zero g

def midpointFuture (g : BasedRealPath E) : BasedRealPath E :=
  midpointLeg ⟨midpointFutureTime, continuous_midpointFutureTime⟩ midpointFutureTime_zero g

def reverseLiftedPath (q : E →+ T) (p : T × BasedRealPath E) : T × BasedRealPath E :=
  (p.1 + q (p.2.1 1),
    ⟨⟨fun r => p.2.1 (unitInterval.symm r) - p.2.1 1,
      (p.2.1.continuous.comp unitInterval.continuous_symm).sub continuous_const⟩,
      by change p.2.1 (unitInterval.symm 0) - p.2.1 1 = 0; simp⟩)

end MidpointLegs

abbrev LiftedPathTorus {d : ℕ} (period : Fin d → ℝ) := ∀ i : Fin d, AddCircle (period i)

instance liftedPathTorusMeasurableSpace {d : ℕ} (period : Fin d → ℝ) :
    MeasurableSpace (LiftedPathTorus period) := borel _

instance {d : ℕ} (period : Fin d → ℝ) : BorelSpace (LiftedPathTorus period) := ⟨rfl⟩

def liftedPathTorusQuotient {d : ℕ} (period : Fin d → ℝ) :
    (Fin d → ℝ) →+ (∀ i : Fin d, AddCircle (period i)) where
  toFun x i := (x i : AddCircle (period i))
  map_zero' := funext fun _ => rfl
  map_add' _ _ := funext fun _ => rfl

theorem continuous_liftedPathTorusQuotient {d : ℕ} (period : Fin d → ℝ) :
    Continuous (liftedPathTorusQuotient period) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (period i)).comp (continuous_apply i)

instance (E : Type*) [MetricSpace E] [Zero E] [CompleteSpace E] [SecondCountableTopology E] :
    StandardBorelSpace (BasedRealPath E) := by
  have hclosed : IsClosed {g : C(I, E) | g 0 = 0} :=
    isClosed_eq (continuous_eval_const (0 : I)) continuous_const
  let : PolishSpace (BasedRealPath E) := hclosed.polishSpace
  infer_instance

instance (E : Type*) [TopologicalSpace E] [Zero E] : Nonempty (BasedRealPath E) :=
  ⟨⟨ContinuousMap.const I 0, rfl⟩⟩

abbrev TorusLiftedPath {d : ℕ} (period : Fin d → ℝ) :=
  LiftedPathTorus period × BasedRealPath (Fin d → ℝ)

section LiftedPaths
variable {d : ℕ} (period : Fin d → ℝ)

/-- The physical center of the original full path. -/
def torusPathCenter (p : TorusLiftedPath period) : LiftedPathTorus period :=
  p.1 + liftedPathTorusQuotient period (p.2.1 midpointTime)

/-- The complete reversed past measured in real increments from the center. -/
def torusPathPast (p : TorusLiftedPath period) : BasedRealPath (Fin d → ℝ) :=
  midpointPast p.2

/-- The complete future measured in real increments from the center. -/
def torusPathFuture (p : TorusLiftedPath period) : BasedRealPath (Fin d → ℝ) :=
  midpointFuture p.2

def reverseTorusLiftedPath : TorusLiftedPath period → TorusLiftedPath period :=
  reverseLiftedPath (liftedPathTorusQuotient period)

theorem measurable_reverseTorusLiftedPath : Measurable (reverseTorusLiftedPath period) := by
  apply Continuous.measurable
  apply Continuous.prodMk
  · exact continuous_fst.add ((continuous_liftedPathTorusQuotient period).comp
      (continuous_basedRealPath_eval continuous_snd continuous_const))
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : TorusLiftedPath period × I =>
      p.1.2.1 (unitInterval.symm p.2) - p.1.2.1 1
    exact (continuous_basedRealPath_eval (continuous_snd.comp continuous_fst)
        (unitInterval.continuous_symm.comp continuous_snd)).sub
      (continuous_basedRealPath_eval (continuous_snd.comp continuous_fst) continuous_const)

abbrev torusMidpointFutureKernel (P : Measure (TorusLiftedPath period)) [IsFiniteMeasure P] :=
  condDistrib (torusPathFuture period) (torusPathCenter period) P

def TorusPathMarkovAtMidpoint (P : Measure (TorusLiftedPath period)) [IsFiniteMeasure P] : Prop :=
  (fun ya => condDistrib (torusPathFuture period)
      (fun p => (torusPathCenter period p, torusPathPast period p)) P ya)
    =ᵐ[P.map (fun p => (torusPathCenter period p, torusPathPast period p))]
      fun ya => torusMidpointFutureKernel period P ya.1

end LiftedPaths

abbrev BasedLiftedTrajectory (E : Type*) [TopologicalSpace E] [Zero E] :=
  {g : C(ℝ≥0, E) // g 0 = 0}

instance (E : Type*) [TopologicalSpace E] [Zero E] [SecondCountableTopology E] :
    SecondCountableTopology (BasedLiftedTrajectory E) :=
  (Topology.IsInducing.subtypeVal
    (t := {g : C(ℝ≥0, E) | g 0 = 0})).secondCountableTopology

abbrev TorusLiftedTrajectory {d : ℕ} (period : Fin d → ℝ) :=
  LiftedPathTorus period × BasedLiftedTrajectory (Fin d → ℝ)

instance torusLiftedTrajectoryMeasurableSpace {d : ℕ} (period : Fin d → ℝ) :
    MeasurableSpace (TorusLiftedTrajectory period) := borel _

instance {d : ℕ} (period : Fin d → ℝ) :
    BorelSpace (TorusLiftedTrajectory period) := ⟨rfl⟩

section Trajectories
variable {d : ℕ} (period : Fin d → ℝ)

def torusTrajectoryPosition (a : ℝ≥0) (p : TorusLiftedTrajectory period) : LiftedPathTorus period :=
  p.1 + liftedPathTorusQuotient period (p.2.1 a)

theorem continuous_trajectoryIncrementEval {X : Type*} [TopologicalSpace X]
    {p : X → TorusLiftedTrajectory period} {time : X → ℝ≥0}
    (hp : Continuous p) (htime : Continuous time) :
    Continuous fun x => (p x).2.1 (time x) :=
  continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp hp)).prodMk htime)

theorem continuous_torusTrajectoryPositionEval :
    Continuous (fun p : TorusLiftedTrajectory period × ℝ≥0 =>
      torusTrajectoryPosition period p.2 p.1) :=
  (continuous_fst.comp continuous_fst).add
    ((continuous_liftedPathTorusQuotient period).comp
      (continuous_trajectoryIncrementEval period continuous_fst continuous_snd))

def torusTrajectoryShift (a : ℝ≥0) (p : TorusLiftedTrajectory period) : TorusLiftedTrajectory period :=
  (torusTrajectoryPosition period a p,
    ⟨⟨fun t => p.2.1 (a + t) - p.2.1 a,
      (p.2.1.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩,
      by change p.2.1 (a + 0) - p.2.1 a = 0; simp⟩)

def torusTrajectoryWindow (a h : ℝ≥0) (p : TorusLiftedTrajectory period) : TorusLiftedPath period :=
  (torusTrajectoryPosition period a p,
    ⟨⟨fun r => p.2.1 (a + h * unitInterval.toNNReal r) - p.2.1 a,
      (p.2.1.continuous.comp (continuous_const.add
        (continuous_const.mul unitInterval.toNNReal_continuous))).sub continuous_const⟩,
      by change p.2.1 (a + h * unitInterval.toNNReal 0) - p.2.1 a = 0; simp⟩)

def torusDurationLaw (P : Measure (TorusLiftedTrajectory period)) (h : ℝ≥0) :
    Measure (TorusLiftedPath period) :=
  P.map (torusTrajectoryWindow period 0 h)

instance (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P] (h : ℝ≥0) :
    IsProbabilityMeasure (torusDurationLaw period P h) := by
  unfold torusDurationLaw
  infer_instance

def TorusLiftedStationary (P : Measure (TorusLiftedTrajectory period)) : Prop :=
  ∀ a : ℝ≥0, P.map (torusTrajectoryShift period a) = P

theorem continuous_torusTrajectoryWindow_duration :
    Continuous (fun tp : ℝ × TorusLiftedTrajectory period =>
      torusTrajectoryWindow period 0 tp.1.toNNReal tp.2) := by
  apply Continuous.prodMk
  · exact (continuous_torusTrajectoryPositionEval period).comp (continuous_snd.prodMk continuous_const)
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : (ℝ × TorusLiftedTrajectory period) × I =>
      p.1.2.2.1 (0 + p.1.1.toNNReal * unitInterval.toNNReal p.2) - p.1.2.2.1 0
    have hp : Continuous (fun p : (ℝ × TorusLiftedTrajectory period) × I => p.1.2) :=
      continuous_snd.comp continuous_fst
    have ht : Continuous (fun p : (ℝ × TorusLiftedTrajectory period) × I =>
        p.1.1.toNNReal * unitInterval.toNNReal p.2) :=
      (continuous_real_toNNReal.comp (continuous_fst.comp continuous_fst)).mul
        (unitInterval.toNNReal_continuous.comp continuous_snd)
    exact
      (continuous_trajectoryIncrementEval period hp (continuous_const.add ht)).sub
        (continuous_trajectoryIncrementEval period hp continuous_const)

theorem measurable_torusTrajectoryWindow_duration :
    Measurable (fun tp : ℝ × TorusLiftedTrajectory period =>
      torusTrajectoryWindow period 0 tp.1.toNNReal tp.2) :=
  (continuous_torusTrajectoryWindow_duration period).measurable

def torusDurationForwardKernel (P : Measure (TorusLiftedTrajectory period)) :
    Kernel ℝ (TorusLiftedPath period) :=
  ((Kernel.id : Kernel ℝ ℝ).prod (Kernel.const ℝ P)).map fun tp =>
    torusTrajectoryWindow period 0 tp.1.toNNReal tp.2

instance (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P] :
    IsMarkovKernel (torusDurationForwardKernel period P) :=
  Kernel.IsMarkovKernel.map _ (measurable_torusTrajectoryWindow_duration period)

def torusDurationReverseKernel (P : Measure (TorusLiftedTrajectory period)) :
    Kernel ℝ (TorusLiftedPath period) :=
  (torusDurationForwardKernel period P).map (reverseTorusLiftedPath period)

instance (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P] :
    IsMarkovKernel (torusDurationReverseKernel period P) :=
  Kernel.IsMarkovKernel.map _ (measurable_reverseTorusLiftedPath period)

end Trajectories

/-! ## The clock observation and weighted moment -/

section Kernels
variable {E α : Type*} [MeasurableSpace E] [MeasurableSpace α]

def midpointKernelAverage (K L : Kernel E α) [IsMarkovKernel K] [IsMarkovKernel L] : Kernel E α :=
  (K + L).withDensity (fun _ _ => ENNReal.ofReal (1 / 2 : ℝ))

end Kernels

section Correlation
variable {Ω : Type*} [MeasurableSpace Ω]

def physicalFrontierCorrelation (S : Measure Ω) (n : ℕ) (l : Ω → ℝ) : ℝ :=
  ∫ ω, Real.cos ((n : ℝ) * l ω) ∂S

end Correlation

open Real in
def sinhc : ℝ → ℝ := dslope Real.sinh 0

def midpointWeight (t : ℝ) : ℝ := sinhc t / Real.cosh t

section HalfLikelihood
variable {α : Type*} [MeasurableSpace α]

def midpointRNLog (P Q : Measure α) : α → ℝ :=
  fun x => llr P Q x / 2

end HalfLikelihood

section Observations
variable {d : ℕ} (period : Fin d → ℝ) (vis : Fin d)

def torusVisibleDisplacement (p : TorusLiftedPath period) : ℝ := p.2.1 1 vis

def torusPathWeightedMoment (P : Measure (TorusLiftedPath period)) : ℝ :=
  let Q := P.map (reverseTorusLiftedPath period)
  ∫ p, midpointWeight (midpointRNLog P Q p) * (torusVisibleDisplacement period vis p)^2
    ∂(ENNReal.ofReal (1 / 2 : ℝ) • (P + Q))

def torusDurationClockCorrelation (P : Measure (TorusLiftedTrajectory period))
    [IsProbabilityMeasure P] (n : ℕ) : ℝ :=
  physicalFrontierCorrelation
    ((expMeasure 1).compProd (midpointKernelAverage
      (torusDurationForwardKernel period P) (torusDurationReverseKernel period P)))
    n (fun tp => torusVisibleDisplacement period vis tp.2)

/-- Exponential-clock cosine observation of the symmetric path experiment agrees with the forward measurement. -/
theorem torusDurationClockCorrelation_eq_forward
    (P : Measure (TorusLiftedTrajectory period)) [IsProbabilityMeasure P] (n : ℕ) :
    torusDurationClockCorrelation period vis P n =
      physicalFrontierCorrelation ((expMeasure 1).compProd (torusDurationForwardKernel period P))
        n (fun tp => torusVisibleDisplacement period vis tp.2) := by sorry

end Observations

/-! ## The signed generator and its literal window -/

namespace Path

def closedWindowNNReal {T : ℝ≥0} (r : Icc (0:ℝ) (T:ℝ)) : ℝ≥0 :=
  ⟨r.val, r.property.1⟩

def nativeRectPeriod {d : Type*} (period : d → ℝ) (z : d → ℤ) : d → ℝ :=
  fun i => period i * (z i : ℝ)

inductive NativeCurrentSign
  | reference
  | forward
  | reversed

def NativeCurrentSign.value : NativeCurrentSign → ℝ
  | .reference => 0
  | .forward => 1
  | .reversed => -1

abbrev NativePolygonalClock := Icc (0 : ℝ) 1

def nativePolygonalPhysicalClock {a b : ℝ} (ab : a ≤ b) :
    C(NativePolygonalClock, Icc a b) where
  toFun t := ⟨a + (b-a) * (t : ℝ), by
    have hab : 0 ≤ b-a := sub_nonneg.mpr ab
    have h0 := mul_nonneg hab t.2.1
    have h1 := mul_le_mul_of_nonneg_left t.2.2 hab
    constructor <;> linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)

def nativePolygonalLimitPath {Ω d : Type*} [Fintype d] {a b : ℝ}
    (ab : a ≤ b) (X : Icc a b → Ω → d → ℝ) (ω : Ω) : C(NativePolygonalClock, d → ℝ) := by
  classical
  exact if h : Continuous (fun t ↦ X (nativePolygonalPhysicalClock ab t) ω) then
    ⟨fun t ↦ X (nativePolygonalPhysicalClock ab t) ω, h⟩ else 0

def nativePhysicalTorusPath {d : ℕ} (period : Fin d → ℝ)
    (p : C(NativePolygonalClock, Fin d → ℝ)) : TorusLiftedPath period :=
  (liftedPathTorusQuotient period (p 0),
    ⟨⟨fun r ↦ p r - p 0, p.continuous.sub continuous_const⟩, sub_self _⟩)

def nativeWeakPhysicalWindowPath {Ω : Type*} {d : ℕ} {a b : ℝ}
    (period : Fin d → ℝ) (ab : a ≤ b) (X : Icc a b → Ω → Fin d → ℝ) :
    Ω → TorusLiftedPath period :=
  nativePhysicalTorusPath period ∘ nativePolygonalLimitPath ab X

namespace Bridge

universe u_3 u_4

abbrev Field (Ω : Type u_3) (ι : Type u_4) := ℝ≥0 → Ω → ι → ℝ

abbrev State (d : ℕ) := Fin d → ℝ

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

section Window
variable {Ω : Type*} {d : ℕ}

def onWindow (T : ℝ≥0) (X : Field Ω (Fin d)) := fun t : Icc (0:ℝ) (T:ℝ) =>
  X (closedWindowNNReal t)

end Window

section Operator
variable {d : ℕ}

def partialAt (i : Fin d) (f : State d → ℝ) (x : State d) :=
  fderiv ℝ f x (Pi.single i 1)

def generator (ρ : State d → ℝ) (M : State d → Mat d) (v : State d → State d)
    (s : NativeCurrentSign) (f : State d → ℝ) (x : State d) :=
  (ρ x)⁻¹ * ∑ j, ∑ i, partialAt i (fun y => (ρ y * M y i j) * partialAt j f y) x
    + s.value * ∑ j, v x j * partialAt j f x

structure Fields (p : State d) where
  ρ : State d → ℝ
  M : State d → Mat d
  v : State d → State d
  pp : ∀ i, 0 < p i
  rp : ∀ x, 0 < ρ x
  rc : ContDiff ℝ 2 ρ
  mc : ∀ i j, ContDiff ℝ 2 fun x => M x i j
  vc : ∀ i, ContDiff ℝ 1 fun x => v x i
  mp : ∀ x, (M x).PosDef
  rper : ∀ x z, ρ (x + nativeRectPeriod p z) = ρ x
  mper : ∀ x z, M (x + nativeRectPeriod p z) = M x
  vper : ∀ x z, v (x + nativeRectPeriod p z) = v x

end Operator

namespace Circle

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} {p : State d}

structure Periodic (F : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X : Field Ω (Fin d)) (D : Fields p) (s : NativeCurrentSign) : Prop where
  ad : ∀ t, Measurable[F t] (X t)
  cont : ∀ ω, Continuous (fun t => X t ω)
  dynkin : ∀ f, ContDiff ℝ (↑(⊤ : ℕ∞)) f → (∀ x m, f (x + nativeRectPeriod p m) = f x) →
    Martingale (fun t ω => f (X t ω) -
      ∫ u in (0:ℝ)..(t:ℝ), generator D.ρ D.M D.v s f (X u.toNNReal ω)) F P

end Circle
end Bridge
end Path
end IntervalScopes

open _root_.C201.AppendixB.Path Path.Bridge

section WindowBinding
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (period : Fin d → ℝ)

def NativeWeakTrajectoryWindowBinding (μ : Measure Ω)
    (ξ : Ω → TorusLiftedTrajectory period) (h : ℝ≥0)
    (X : Icc (0 : ℝ) (h : ℝ) → Ω → Fin d → ℝ) : Prop :=
  ∀ᵐ ω ∂μ,
    liftedPathTorusQuotient period (X ⟨0, left_mem_Icc.2 (NNReal.coe_nonneg h)⟩ ω) = (ξ ω).1 ∧
    ∀ t, X t ω - X ⟨0, left_mem_Icc.2 (NNReal.coe_nonneg h)⟩ ω =
      (ξ ω).2.1 (t : ℝ).toNNReal

end WindowBinding

open scoped ContDiff

structure GeneratorLaw (Ω : Type*) [mΩ : MeasurableSpace Ω] {d : ℕ}
    (p : State d) (vis : Fin d) where
  D : Fields p
  P : ProbabilityMeasure Ω
  angle : p vis = 2 * Real.pi
  ξ : Ω → TorusLiftedTrajectory p
  meas : Measurable ξ
  stat : TorusLiftedStationary p ((P:Measure Ω).map ξ)
  markov : ∀ h : ℝ≥0, 0 < h → TorusPathMarkovAtMidpoint p
    (torusDurationLaw p ((P:Measure Ω).map ξ) h)
  F : Filtration ℝ≥0 mΩ
  G : Filtration ℝ≥0 mΩ
  X : Field Ω (Fin d)
  Y : Field Ω (Fin d)
  forward : Bridge.Circle.Periodic F (P:Measure Ω) X D .forward
  backward : Bridge.Circle.Periodic G (P:Measure Ω) Y D .reversed
  bind : ∀ h, NativeWeakTrajectoryWindowBinding p (P:Measure Ω) ξ h (onWindow h X)
  reverse : ∀ h : ℝ≥0,
    (P:Measure Ω).map (nativeWeakPhysicalWindowPath p h.coe_nonneg (onWindow h Y)) =
      (torusDurationLaw p ((P:Measure Ω).map ξ) h).map (reverseTorusLiftedPath p)

namespace GeneratorLaw

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {p : State d}
  {vis : Fin d} (A : GeneratorLaw Ω p vis)

abbrev law := (A.P:Measure Ω).map A.ξ

instance prob : IsProbabilityMeasure A.law :=
  (Measure.isProbabilityMeasure_map_iff A.meas.aemeasurable).2 inferInstance

def m := ∫ a, A.D.M (A.X 0 a) vis vis ∂(A.P:Measure Ω)

def σ := ∫ a, dotProduct (A.D.v (A.X 0 a))
  ((A.D.M (A.X 0 a))⁻¹.mulVec (A.D.v (A.X 0 a))) ∂(A.P:Measure Ω)

def C (n : ℕ) := torusDurationClockCorrelation p vis A.law n

structure Regular : Prop where
  density : ContDiff ℝ ∞ A.D.ρ
  matrix : ∀ i j, ContDiff ℝ ∞ fun x => A.D.M x i j
  current : ∀ i, ContDiff ℝ ∞ fun x => A.D.v x i
  divergence : ∀ x, (∑ i, deriv (fun t : ℝ =>
    let z := x + t • (Pi.single i 1 : State d)
    A.D.ρ z * A.D.v z i) 0) = 0
  initial : ∃ (η : Measure (LiftedPathTorus p)) (ρ : LiftedPathTorus p → ℝ),
    IsProbabilityMeasure η ∧ η.IsAddLeftInvariant ∧ Continuous ρ ∧
    (∀ x, ρ (liftedPathTorusQuotient p x) = A.D.ρ x) ∧
    (∫ x, ρ x ∂η) = 1 ∧
    ∀ g : LiftedPathTorus p → ℝ, Measurable g →
      (∫ a, g (A.ξ a).1 ∂(A.P:Measure Ω)) = ∫ q, ρ q * g q ∂η

end GeneratorLaw

/-! ## The excursion frontier and the prescribed-observation price -/

def frontierTilt (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / Real.tanh u

def frontierMoment (n : ℕ) (l u : ℝ) : ℝ :=
  frontierTilt u * (2 * (1 - Real.cos ((n : ℝ) * l)) / l ^ 2)

def frontierEnergy (l u : ℝ) : ℝ :=
  4 * u ^ 2 / l ^ 2

inductive FrontierGenerator
  | null
  | brownian
  | excursion (l u : ℝ) (length_pos : 0 < l) (length_le_pi : l ≤ Real.pi)
      (tilt_nonneg : 0 ≤ u)

abbrev FrontierTriple := ℝ × ℝ × ℝ

def frontierVector : FrontierGenerator → FrontierTriple
  | .null => (0, 0, 0)
  | .brownian => (1, 4, 0)
  | .excursion l u _ _ _ => (frontierMoment 1 l u, frontierMoment 2 l u, frontierEnergy l u)

def frontierEpigraph : Set FrontierTriple :=
  closedConvexHull ℝ {x | ∃ g : FrontierGenerator,
    x.1 = (frontierVector g).1 ∧ x.2.1 = (frontierVector g).2.1 ∧
      (frontierVector g).2.2 ≤ x.2.2}

def lowerFrontier (r : ℝ) : ℝ≥0∞ :=
  ⨅ e : {e : ℝ // (1, r, e) ∈ frontierEpigraph}, ENNReal.ofReal e

namespace Selector

abbrev Plane := ℝ × ℝ

namespace Common.Restart.Actual

def p : Fin 3 → ℝ := ![2*Real.pi,1,1]

end Common.Restart.Actual
end Selector

open Selector Selector.Common Selector.Common.Restart

def compatibleRates (b : ℝ) (T : Plane) : Set ℝ :=
  {e | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (d : ℕ) (p : State d)
    (vis : Fin d) (A : GeneratorLaw Ω p vis), A.Regular ∧
    A.m = b ∧ A.C 1 = T.1 ∧ A.C 2 = T.2 ∧ e = A.σ / A.m}

def compatiblePrice (b : ℝ) (T : Plane) := sInf (compatibleRates b T)

/-- The state space is the compact connected product of the actual circles. -/
theorem GeneratorLaw.torus {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : State d}
    {vis : Fin d} (A : GeneratorLaw Ω p vis) :
    CompactSpace (LiftedPathTorus p) ∧ ConnectedSpace (LiftedPathTorus p) := by sorry

namespace GeneratorLaw

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {p : State d}
  {vis : Fin d} (A : GeneratorLaw Ω p vis)

/-- Equation (11), the signed full-path weighted displacement estimate in clock units. -/
theorem weighted (s : ℝ≥0) :
    torusPathWeightedMoment p vis (torusDurationLaw p A.law s) ≤ 2 * A.m * (s:ℝ) := by sorry

open InformationTheory in
/-- The fixed-window path KL divergence against actual reversal is bounded by duration times the entropy rate. -/
theorem entropy (h : ℝ≥0) (hh : 0 < h) :
    klDiv (torusDurationLaw p A.law h)
      ((torusDurationLaw p A.law h).map (reverseTorusLiftedPath p)) ≤
      ENNReal.ofReal (A.σ * (h:ℝ)) := by sorry

/-- The normalized observations and cost lie in the closed convex upper epigraph. -/
theorem epigraph :
    0 < A.m ∧
    ((1 - A.C 1) / A.m, (1 - A.C 2) / A.m,
      A.σ / A.m) ∈ frontierEpigraph := by sorry

end GeneratorLaw

/-- The universal price lower bound permits varying dimensions, periods and probability spaces. -/
theorem compatible_liminf {J : Type*} {f : Filter J} [NeBot f] [f.IsCountablyGenerated]
    {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {d : J → ℕ}
    {p : ∀ j, State (d j)} {vis : ∀ j, Fin (d j)}
    (A : ∀ j, GeneratorLaw (Ω j) (p j) (vis j)) {r : ℝ}
    (hm : Tendsto (fun j => (A j).m) f (𝓝 0))
    (h₁ : ∀ᶠ j in f, (A j).C 1 = (1 + (A j).m)⁻¹)
    (h₂ : Tendsto (fun j => (1 - (A j).C 2) / (A j).m) f (𝓝 r)) :
    lowerFrontier r ≤ liminf (fun j => ENNReal.ofReal ((A j).σ / (A j).m)) f := by sorry

/-- The exact prescribed-observation infimum converges to the frontier, with smooth three-torus witnesses. -/
theorem appendixB_sharp_price {A : Type*} {f : Filter A} {m C₁ C₂ : A → ℝ} {r : ℝ}
    (hr : 0 < r) (hr4 : r < 4) (hm : Tendsto m f (𝓝 0)) (hp : ∀ᶠ i in f, 0 < m i)
    (hC₁ : ∀ᶠ i in f, C₁ i = (1 + m i)⁻¹)
    (hC₂ : Tendsto (fun i => (1 - C₂ i) / m i) f (𝓝 r)) :
    lowerFrontier r ≠ ⊤ ∧
    (∀ᶠ i in f, (compatibleRates (m i) (C₁ i,C₂ i)).Nonempty ∧
      BddBelow (compatibleRates (m i) (C₁ i,C₂ i))) ∧
    Tendsto (fun i => compatiblePrice (m i) (C₁ i,C₂ i)) f (𝓝 (lowerFrontier r).toReal) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : GeneratorLaw Ω Actual.p 0),
        Q.Regular ∧ Q.m = m i ∧ Q.C 1 = C₁ i ∧ Q.C 2 = C₂ i ∧
          Q.σ / Q.m ≤ (lowerFrontier r).toReal + ε := by sorry

end C201.AppendixB
