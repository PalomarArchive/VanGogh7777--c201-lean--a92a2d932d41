/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module
public import NativeAppendixBUniformUpper
@[expose] public section
noncomputable section
open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff
namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided Cells
variable {ι : Type} [Fintype ι] [Nonempty ι]

abbrev Pt := Horizontal × SelectorCircle
abbrev CoverPt := CellVector × ℝ
abbrev World (ι : Type) := Sample ι (Fin 2) Horizontal

def origin (x : World ι) : Pt := (x.1,x.2.1.1)
def projectPt (x : CoverPt) : Pt := (quotient x.1, (x.2 : SelectorCircle))

omit [Nonempty ι] in
theorem origin_law :
    MeasurePreserving (origin (ι:=ι)) (selectorOperationalLaw haar) (haar.prod selectorHaar) := by
  have h : MeasurePreserving Prod.fst selectorLaw selectorHaar := measurePreserving_fst
  exact (MeasurePreserving.id haar).prod
    (h.comp (measurePreserving_fst (μ:=selectorLaw) (ν:=blockNoiseLaw)))

theorem projectPt_law :
    MeasurePreserving projectPt (liftLaw.prod selectorIntervalHaar) (haar.prod selectorHaar) := by
  have e : (volume : Measure SelectorCircle) = selectorHaar := by
    change ENNReal.ofReal 1 • Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts SelectorCircle) = _
    rw [ENNReal.ofReal_one,one_smul]
    rfl
  have h := AddCircle.measurePreserving_mk 1 0
  rw [zero_add,e] at h
  exact quotient_preserves.prod h

namespace Cells
variable (D : Cells ι Horizontal) (k : ℕ) (p : Plane) (γ : ℝ)
def rho (q : Pt) : ℝ := ∑ i, (D.w p i:ℝ) * (D.blend k).a i q.2 * D.d i q.1
def law := physicalLaw ((D.blend k).density (Fin 2)) (selectorOperationalLaw haar) (γ,p)
theorem rho_cont : Continuous (rho D k p) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (((D.blend k).a i).continuous.comp continuous_snd)).mul
      ((D.d i).continuous.comp continuous_fst)

theorem rho_pos (x : World ι) : 0 < rho D k p (origin x) :=
  (mul_pos D.hp D.hl).trans_le ((D.blend k).density_lower (((0:ℝ),p),x))

theorem expectation (g : Pt → ℝ) (hg : Measurable g) :
    (∫ x, g (origin x) ∂law D k p γ) =
      ∫ z, rho D k p (projectPt z) * g (projectPt z) ∂liftLaw.prod selectorIntervalHaar := by
  let F (q : Pt) := rho D k p q * g q
  have hF : Measurable F := (rho_cont D k p).measurable.mul hg
  have h : Measurable (fun x : World ι => ENNReal.ofReal (rho D k p (origin x))) :=
    ((rho_cont D k p).measurable.comp origin_law.measurable).ennreal_ofReal
  change (∫ x, g (origin x) ∂(selectorOperationalLaw haar).withDensity
    (fun x => ENNReal.ofReal (rho D k p (origin x)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul h (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (rho_pos D k p _).le,smul_eq_mul]
  have f := integral_map (origin_law (ι:=ι)).aemeasurable hF.aestronglyMeasurable
  have e := integral_map projectPt_law.aemeasurable hF.aestronglyMeasurable
  rw [origin_law.map_eq] at f
  rw [projectPt_law.map_eq] at e
  exact f.symm.trans e
end Cells
end C201.AppendixB.Selector.Common
