/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! # The canonical scalar pre-Brownian law and its dyadic increment bounds -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Set
open scoped NNReal ENNReal Topology

namespace C201.AppendixB.Brownian

abbrev RawPath := ℝ≥0 → ℝ

/-- Kolmogorov's extension of the literal Gaussian finite-dimensional family. -/
def rawMeasure : Measure RawPath :=
  projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure rawMeasure := by
  unfold rawMeasure
  infer_instance

theorem raw_isPreBrownian : IsPreBrownianReal (fun t (w : RawPath) => w t) rawMeasure where
  hasLaw I := ⟨I.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

/-- Only finiteness and variance scaling of the centered normal fourth moment are needed. -/
def standardFourth : ℝ := ∫ x : ℝ, ‖x‖ ^ 4 ∂gaussianReal 0 1

theorem standardFourth_nonneg : 0 ≤ standardFourth := integral_nonneg fun _ => by positivity

private theorem normal_fourth_integrable (v : ℝ≥0) :
    Integrable (fun x : ℝ => ‖x‖ ^ 4) (gaussianReal 0 v) := by
  exact (memLp_id_gaussianReal' (μ := 0) (v := v) 4 (by simp)).integrable_norm_pow
    (p := 4) (by decide)

theorem normal_fourth_eq (v : ℝ≥0) :
    (∫ x : ℝ, ‖x‖ ^ 4 ∂gaussianReal 0 v) = (v : ℝ)^2 * standardFourth := by
  have hs : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt v.coe_nonneg
  rw [← hs, integral_map (by fun_prop) (by fun_prop)]
  simp only [norm_mul, mul_pow, integral_const_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (v : ℝ) ^ 4 * standardFourth = _
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt v.coe_nonneg]

/-- Fourth-moment Markov bound for the actual unconditioned coordinate increment. -/
theorem raw_increment_tail (s t : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    rawMeasure.real {w | a < dist (w s) (w t)} ≤
      ((dist s t)^2 * standardFourth) / a^4 := by
  let X : RawPath → ℝ := fun w => w s - w t
  let v := nndist (s : ℝ) (t : ℝ)
  have hX : HasLaw X (gaussianReal 0 v) rawMeasure := raw_isPreBrownian.hasLaw_sub s t
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := rawMeasure)
    (f := fun w => ‖X w‖ ^ 4) (ae_of_all _ fun _ => by positivity)
    (hX.integrable_comp (f := fun x : ℝ => ‖x‖ ^ 4) (normal_fourth_integrable v)) (a^4)
  have hset : {w : RawPath | a < dist (w s) (w t)} ⊆ {w | a^4 ≤ ‖X w‖ ^ 4} := by
    intro w hw
    exact pow_le_pow_left₀ ha.le (by simpa [dist_eq_norm, X] using hw.le) 4
  apply (le_div_iff₀ (by positivity : 0 < a^4)).2
  rw [mul_comm]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hset) (by positivity)
    _ ≤ _ := hm
    _ = _ := (hX.integral_comp (f := fun x : ℝ => ‖x‖^4) (by fun_prop)).trans
      (normal_fourth_eq v)

def mesh (k : ℕ) : ℝ := (1/2 : ℝ)^k
def tolerance (k : ℕ) : ℝ := (7/8 : ℝ)^k
def node (k i : ℕ) : ℝ≥0 := (i : ℝ≥0) / (2 : ℝ≥0)^k

theorem node_dist (k i : ℕ) : dist (node k i) (node k (i+1)) = mesh k := by
  change dist (node k i : ℝ) (node k (i+1) : ℝ) = _
  rw [Real.dist_eq]
  simp only [node, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat,
    Nat.cast_add, Nat.cast_one]
  push_cast
  have hp : 0 < (2 : ℝ)^k := by positivity
  rw [← sub_div, show (i : ℝ) - (i + 1) = -1 by ring, abs_div, abs_neg, abs_one,
    abs_of_pos hp]
  simp [mesh, one_div]

private theorem geometric_bad_event {D : ℕ → Set RawPath} {C r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ k, rawMeasure.real (D k) ≤ C*r^k) : ∀ᵐ w ∂rawMeasure, ∀ᶠ k in atTop, w ∉ D k := by
  have hs := (summable_geometric_of_lt_one hr hr').mul_left C
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
  apply tsum_le_tsum
  intro k
  change rawMeasure (D k) ≤ ENNReal.ofReal (C*r^k)
  rw [← ofReal_measureReal (μ := rawMeasure) (s := D k)]
  exact ENNReal.ofReal_le_ofReal (h k)

/-- On every fixed bounded window all adjacent dyadic increments eventually obey
one geometric tolerance, simultaneously in the node index. -/
theorem ae_dyadic_edges (H : ℕ) : ∀ᵐ w ∂rawMeasure, ∀ᶠ k in atTop,
    ∀ i : ℕ, i < H * 2^k → dist (w (node k i)) (w (node k (i+1))) ≤ tolerance k := by
  let E k (i : Fin (H * 2^k)) := {w : RawPath | tolerance k <
    dist (w (node k i)) (w (node k (i.1+1)))}
  have bound (k : ℕ) : rawMeasure.real (⋃ i, E k i) ≤
      ((H : ℝ)*standardFourth) * ((1/2 : ℝ)/(7/8 : ℝ)^4)^k := by
    calc
      _ ≤ ∑ i, rawMeasure.real (E k i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin (H * 2^k), ((mesh k)^2 * standardFourth) / (tolerance k)^4 := by
        apply Finset.sum_le_sum
        intro i _
        simpa [E, node_dist] using raw_increment_tail (node k i) (node k (i.1+1))
          (a := tolerance k) (by unfold tolerance; positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mesh, tolerance]
        rw [pow_right_comm (1/2 : ℝ) k 2, pow_right_comm (7/8 : ℝ) k 4]
        rw [div_pow (1/2 : ℝ) ((7/8 : ℝ)^4) k]
        have h : (2 : ℝ)^k * ((1/2 : ℝ)^2)^k = (1/2 : ℝ)^k := by
          rw [← mul_pow]; norm_num
        calc
          _ = (H : ℝ)*standardFourth * (2^k * (((1/2 : ℝ)^2)^k)) / (((7/8 : ℝ)^4)^k) := by ring
          _ = _ := by rw [h]; ring
  have h := geometric_bad_event (D := fun k => ⋃ i, E k i) (by norm_num) (by norm_num) bound
  filter_upwards [h] with w hw
  filter_upwards [hw] with k hk i hi
  exact le_of_not_gt fun hbad => hk (mem_iUnion.mpr ⟨⟨i, hi⟩, hbad⟩)

/-- If dates approach a fixed date at dyadic speed, their actual coordinates
converge almost surely at that date. -/
theorem raw_eval_ae_tendsto (t : ℝ≥0) (d : ℕ → ℝ≥0)
    (hd : ∀ k, dist (d k) t ≤ mesh k) :
    ∀ᵐ w ∂rawMeasure, Tendsto (fun k => w (d k)) atTop (𝓝 (w t)) := by
  let D k := {w : RawPath | tolerance k < dist (w (d k)) (w t)}
  have bound (k : ℕ) : rawMeasure.real (D k) ≤
      standardFourth * (((1/2 : ℝ)^2)/(7/8 : ℝ)^4)^k := by
    refine (raw_increment_tail _ _ (a := tolerance k) (by unfold tolerance; positivity)).trans ?_
    calc
      _ ≤ (mesh k ^ 2 * standardFourth) / tolerance k ^ 4 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (hd k) 2)
              standardFourth_nonneg) (by positivity)
      _ = _ := by
        unfold mesh tolerance
        rw [pow_right_comm (1/2 : ℝ) k 2, pow_right_comm (7/8 : ℝ) k 4, div_pow ((1/2 : ℝ)^2) ((7/8 : ℝ)^4) k]
        ring
  have h := geometric_bad_event (D := D) (by norm_num) (by norm_num) bound
  have h0 : Tendsto tolerance atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (7/8 : ℝ)) (by norm_num)
  filter_upwards [h] with w hw
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hw, h0.eventually (gt_mem_nhds hε)] with k hk hk'
  exact (le_of_not_gt hk).trans_lt hk'

end C201.AppendixB.Brownian
