/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import NativeBrownianDyadicLaw
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # A continuous Brownian witness on the original half-line -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace C201.AppendixB.Brownian

def cell (k : ℕ) (t : ℝ≥0) : ℕ := ⌊(2 : ℝ)^k * (t : ℝ)⌋₊

private theorem cell_lower (k : ℕ) (t : ℝ≥0) : (cell k t : ℝ) ≤ (2 : ℝ)^k * t :=
  Nat.floor_le (mul_nonneg (by positivity) t.coe_nonneg)

private theorem cell_upper (k : ℕ) (t : ℝ≥0) : (2 : ℝ)^k * t < (cell k t : ℝ) + 1 :=
  Nat.lt_floor_add_one _

private theorem node_coe (k i : ℕ) : (node k i : ℝ) = (i : ℝ)/(2:ℝ)^k := by simp [node]

private theorem left_dist (k : ℕ) (t : ℝ≥0) : dist (node k (cell k t)) t ≤ mesh k := by
  have hp : 0 < (2:ℝ)^k := by positivity
  change dist (node k (cell k t) : ℝ) (t : ℝ) ≤ _
  rw [Real.dist_eq, node_coe, abs_of_nonpos (sub_nonpos.mpr
    ((div_le_iff₀ hp).2 (by simpa [mul_comm] using cell_lower k t)))]
  rw [show mesh k = 1/(2:ℝ)^k by simp [mesh, one_div]]
  have h := cell_upper k t
  field_simp
  linarith

private theorem still_in_window {H k : ℕ} {t : ℝ≥0} (ht : (t : ℝ) < H) :
    cell k t < H * 2^k := by
  unfold cell
  apply (Nat.floor_lt (by positivity)).2
  push_cast
  simpa [mul_comm] using mul_lt_mul_of_pos_left ht (by positivity : 0 < (2 : ℝ)^k)

private theorem child_index (k : ℕ) (t : ℝ≥0) :
    cell (k+1) t = 2 * cell k t ∨ cell (k+1) t = 2 * cell k t + 1 := by
  have a := cell_lower k t
  have b := cell_upper k t
  have c := cell_lower (k+1) t
  have d := cell_upper (k+1) t
  rw [pow_succ] at c d
  have h₁ : (2 * cell k t : ℕ) ≤ cell (k+1) t := by
    by_contra! e
    have h : (cell (k+1) t : ℝ) + 1 ≤ 2 * (cell k t : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt e)
    linarith
  have h₂ : cell (k+1) t < 2 * cell k t + 2 := by
    by_contra! e
    have h : 2 * (cell k t : ℝ) + 2 ≤ (cell (k+1) t : ℝ) := by exact_mod_cast e
    linarith
  omega

private theorem even_node (k i : ℕ) : node (k+1) (2*i) = node k i := by
  apply NNReal.eq
  rw [node_coe, node_coe, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

def leftSample (w : RawPath) (k : ℕ) (t : ℝ≥0) : ℝ := w (node k (cell k t))

/-- One common half-line formula, independent of the bounded window used for convergence. -/
def continuousVersion (t : ℝ≥0) (w : RawPath) : ℝ :=
  (limsup (fun k => (leftSample w k t : EReal)) atTop).toReal

private theorem continuousVersion_eq {w : RawPath} {t : ℝ≥0} {a : ℝ}
    (h : Tendsto (fun k => leftSample w k t) atTop (𝓝 a)) : continuousVersion t w = a := by
  unfold continuousVersion
  have he : Tendsto (fun k => (leftSample w k t : EReal)) atTop (𝓝 (a : EReal)) :=
    (continuous_coe_real_ereal.tendsto a).comp h
  rw [he.limsup_eq]
  rfl

theorem continuousVersion_measurable (t : ℝ≥0) : Measurable (continuousVersion t) := by
  apply Measurable.ereal_toReal
  apply Measurable.limsup
  intro k
  exact (measurable_pi_apply (node k (cell k t))).coe_real_ereal

theorem raw_ae_eq_continuousVersion (t : ℝ≥0) :
    (fun w : RawPath => w t) =ᵐ[rawMeasure] continuousVersion t := by
  filter_upwards [raw_eval_ae_tendsto t _ (fun k => left_dist k t)] with w hw
  exact (continuousVersion_eq hw).symm

private def EdgeBound (w : RawPath) (H k : ℕ) : Prop :=
  ∀ i : ℕ, i < H * 2^k → dist (w (node k i)) (w (node k (i+1))) ≤ tolerance k

private theorem sample_step {w : RawPath} {H k : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) < H) (he : EdgeBound w H (k+1)) :
    dist (leftSample w k t) (leftSample w (k+1) t) ≤ tolerance k := by
  unfold leftSample
  rcases child_index k t with h|h
  · rw [h, even_node, dist_self]
    unfold tolerance
    positivity
  · have hin := still_in_window (k := k+1) ht
    rw [h] at hin
    rw [h, ← even_node k (cell k t)]
    refine (he _ (by omega)).trans ?_
    unfold tolerance
    rw [pow_succ]
    linarith [show 0 ≤ (7/8 : ℝ)^k by positivity]

/-- A uniform error for *all* dates of a bounded window on an eventually-good path. -/
private theorem sample_limit_bound {w : RawPath} {H J : ℕ}
    (hw : ∀ k ≥ J, EdgeBound w H k) {t : ℝ≥0} (ht : (t : ℝ) < H) {n : ℕ} (hn : J ≤ n) :
    dist (leftSample w n t) (continuousVersion t w) ≤ 8*tolerance n := by
  let f j := leftSample w (j+n) t
  have adj (j : ℕ) : dist (f j) (f (j+1)) ≤ tolerance n * (7/8 : ℝ)^j := by
    change dist (leftSample w (j+n) t) (leftSample w (j+1+n) t) ≤ _
    rw [show j+1+n = (j+n)+1 by omega]
    simpa [tolerance, pow_add, mul_comm] using
      sample_step ht (hw (j+n+1) (by omega))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (7/8 : ℝ) (tolerance n) (by norm_num) adj)
  have hfull : Tendsto (fun k => leftSample w k t) atTop (𝓝 a) :=
    (tendsto_add_atTop_iff_nat n).1 ha
  rw [continuousVersion_eq hfull]
  have hb := dist_le_of_le_geometric_of_tendsto₀ (7/8 : ℝ) (tolerance n) (by norm_num) adj ha
  simpa [f, div_eq_mul_inv, mul_comm] using (show dist (f 0) a ≤ 8 * tolerance n by
    convert hb using 1; ring)

private theorem sample_neighbors {w : RawPath} {H k : ℕ} (he : EdgeBound w H k)
    {s t : ℝ≥0} (hs : (s : ℝ) < H) (ht : (t : ℝ) < H)
    (hd : dist s t < mesh k) : dist (leftSample w k s) (leftSample w k t) ≤ tolerance k := by
  have hds := hd
  change dist (s : ℝ) (t : ℝ) < mesh k at hds
  rw [Real.dist_eq, show mesh k = 1/(2:ℝ)^k by simp [mesh, one_div],
    lt_div_iff₀ (by positivity), ← abs_of_pos (by positivity : 0 < (2:ℝ)^k),
    ← abs_mul, abs_lt] at hds
  have step (u v : ℝ≥0) (hg : (2:ℝ)^k*((u:ℝ)-(v:ℝ)) < 1) : cell k u ≤ cell k v + 1 := by
    by_contra! hh
    have hh' : (cell k v : ℝ)+2 ≤ (cell k u : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith [cell_lower k u, cell_upper k v]
  have hst := step s t (by linarith [hds.2])
  have hts := step t s (by linarith [hds.1])
  rcases (show cell k t = cell k s ∨ cell k t = cell k s + 1 ∨ cell k s = cell k t + 1 by omega)
    with h|h|h
  · simp only [leftSample, h, dist_self]
    unfold tolerance
    positivity
  · simpa only [leftSample, h] using he (cell k s) (still_in_window hs)
  · rw [dist_comm]
    simpa only [leftSample, h] using he (cell k t) (still_in_window ht)

theorem continuousVersion_ae_continuous : ∀ᵐ w ∂rawMeasure, Continuous (continuousVersion · w) := by
  have every : ∀ᵐ w ∂rawMeasure, ∀ H : ℕ, ∀ᶠ k in atTop, EdgeBound w H k :=
    ae_all_iff.2 ae_dyadic_edges
  filter_upwards [every] with w hw
  apply Metric.continuous_iff.2
  intro t ε hε
  obtain ⟨H, hH⟩ := exists_nat_gt ((t : ℝ)+1)
  have ht : (t : ℝ) < H := by linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hw H)
  have h0 : Tendsto (fun k => 17 * tolerance k) atTop (𝓝 0) := by
    simpa [tolerance] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (7/8 : ℝ)) (by norm_num)).const_mul 17
  obtain ⟨n, hn, hnε⟩ := ((eventually_ge_atTop J).and (h0.eventually (gt_mem_nhds hε))).exists
  refine ⟨min 1 (mesh n), lt_min (by norm_num) (by unfold mesh; positivity), ?_⟩
  intro s hs
  have hst := hs.trans_le (min_le_left _ _)
  change dist (s : ℝ) (t : ℝ) < 1 at hst
  rw [Real.dist_eq, abs_lt] at hst
  have hsH : (s : ℝ) < H := by linarith [hst.2]
  have hm := sample_neighbors (hJ n hn) hsH ht (hs.trans_le (min_le_right _ _))
  have hsa := sample_limit_bound hJ hsH hn
  have hta := sample_limit_bound hJ ht hn
  rw [dist_comm] at hsa
  calc
    _ ≤ dist (continuousVersion s w) (leftSample w n s) +
        dist (leftSample w n s) (leftSample w n t) + dist (leftSample w n t) (continuousVersion t w) :=
      (dist_triangle _ (leftSample w n t) _).trans
        (add_le_add (dist_triangle _ (leftSample w n s) _) le_rfl)
    _ < ε := by linarith

/-- The actual canonical probability space carries a real Brownian motion on all nonnegative times. -/
theorem continuousVersion_isBrownian : IsBrownianReal continuousVersion rawMeasure :=
  ⟨raw_isPreBrownian.congr raw_ae_eq_continuousVersion, continuousVersion_ae_continuous⟩

end C201.AppendixB.Brownian
