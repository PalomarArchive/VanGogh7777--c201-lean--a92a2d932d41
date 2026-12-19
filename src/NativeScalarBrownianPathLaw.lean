/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import NativeBrownianStationaryPath
public import NativeBrownianDyadicPath

/-! # The actual scalar continuous Brownian path law -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace C201.AppendixB

/-- The genuine scalar law induced by the pinned continuous Brownian construction. -/
def nativeScalarBrownianPathLaw : Measure ScalarBrownianPath :=
  Classical.choose (exists_basedBrownianLaw Brownian.continuousVersion_isBrownian
    Brownian.continuousVersion_measurable)

theorem nativeScalarBrownianPathLaw_readback :
    ∃ F : Brownian.RawPath → ScalarBrownianPath, Measurable F ∧
      Brownian.rawMeasure.map F = nativeScalarBrownianPathLaw ∧
      (∀ᵐ ω ∂Brownian.rawMeasure, ∀ t, (F ω).1 t = Brownian.continuousVersion t ω) ∧
      IsPreBrownianReal (fun t (w : ScalarBrownianPath) => w.1 t) nativeScalarBrownianPathLaw :=
  Classical.choose_spec (exists_basedBrownianLaw Brownian.continuousVersion_isBrownian
    Brownian.continuousVersion_measurable)

theorem nativeScalarBrownianPathLaw_isPreBrownian :
    IsPreBrownianReal (fun t (w : ScalarBrownianPath) => w.1 t) nativeScalarBrownianPathLaw := by
  obtain ⟨_, _, _, _, h⟩ := nativeScalarBrownianPathLaw_readback
  exact h

instance nativeScalarBrownianPathLaw_probability : IsProbabilityMeasure nativeScalarBrownianPathLaw :=
  (nativeScalarBrownianPathLaw_isPreBrownian.hasLaw_eval 0).isProbabilityMeasure

end C201.AppendixB
