/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov
public import MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Unconditional 3D Gromov / Burago–Ivanov Flat Filling-Volume Minimality for
# Lipschitz McShane Extensions (AH66)

Completely removes the regularity assumption `hΦ_c2` from
`MichelBoundaryRigidityBuragoIvanov.michel_boundary_rigidity_from_mcshane_3D` **without**
requiring Rademacher's theorem or weak Jacobians, by combining polynomial mollification
(`contDiff_mollify3D_two`) of the raw Lipschitz McShane extension with a smooth boundary-collar
blending map whose collar Jacobian determinant is bounded **uniformly independently of the collar
width `r` and mollification scale `h`**:

1. **Compact Cube Thickening, Smooth Collar Cutoff & Metric Bounds (`Section 1`):**
   - `closedBox3`, `isCompact_closedBox3`, `exists_thickening_closedBox3`: compact closed cube
     `[-L/2, L/2]³ ⊆ interior Ω` admits a uniform closed cube thickening
     `closedBox3 (L + 4 δ_Ω) ⊆ Ω`.
   - `collarStep1D`, `collarBeta`, `collarChi`: explicit `C²` tensor-product cutoff equal to `0`
     on all six faces of `∂Q_L`, equal to `1` on the inner cube `closedBox3 (L - 2 r)`, and
     satisfying `|∂_j χ_r(x)| ≤ 4 / r`.
   - `exists_metric_bounds_closedBox3`: uniform upper/lower quadratic-form bounds `C_g, c_g > 0`,
     straight-line Riemannian distance bound `d_g(a, b) ≤ C_g ‖a - b‖` on `closedBox3 M ⊆ Ω`,
     and uniform `(1 + ε)` modulus of continuity of `riemSpeed g` on `closedBox3 L`.

2. **Mollified McShane Extension (`Section 2`):**
   - `mcshaneTruncCoord` & `mollifiedMcShaneMap`: truncating `mcshaneExt` to `K = closedBox3 M`
     and convolving with `polyMollifier3D h` yields an unconditionally `ContDiff ℝ 2` map `Φ_h`
     satisfying `|D(Φ_h i)(x) v| ≤ (1 + ε) riemSpeed g x v`, `‖∇Φ_{h,i}(x)‖²_{g(x)⁻¹} ≤ (1 + ε)²`,
     and `|det(DΦ_h(x))| ≤ (1 + ε)³ √(det g(x))` on `closedBox3 L`, plus `|Φ_{h,i}(x) - x_i| = O(r)`
     for every `x` within distance `r` of a boundary point `p ∈ B ∩ closedBox3 L` when `h ≤ r`.

3. **Collar Blending & Unconditional Filling-Volume Minimality (`Section 3`):**
   - `collarBlendMap`: `Ψ_{h, r}(x) = x + χ_r(x) • (Φ_h(x) - x)` is `ContDiff ℝ 2`, fixes all
     six faces of `∂Q_L` pointwise (hence `∫_{Q_L} det(DΨ_{h, r}) = L³` by
     `integral_det_fderiv_box_3D`), agrees with `Φ_h` with identical Fréchet derivative on
     `closedBox3 (L - 2 r)`, and satisfies `|det(DΨ_{h, r}(x))| ≤ M_col` on `Q_L \ Q_{L - 2 r}`
     uniformly in `h, r` (the `O(r)` boundary distance cancels the `O(1/r)` cutoff gradient).
   - `gromov_flat_filling_volume_minimality_lipschitz_3D`: sending `r → 0⁺` then `ε → 0⁺` gives
     **unconditional `L³ ≤ Vol(Q_L, g)`** from `‖p - q‖ ≤ d_g(p, q)` on `B × B` alone.

4. **Unconditional Quantitative `L²` Stability, Approximate `C²` Isometries & Capstone
   (`Section 4`):**
   - `gromov_flat_filling_quantitative_stability_lipschitz_3D`: for every `η > 0`, constructs an
     explicit strictly `g`-1-Lipschitz `ContDiff ℝ 2` map `Φ` on `closedBox3 L` with
     `sup_{B ∩ closedBox3 L} ‖Φ - id‖ ≤ η` and
     $$\int_{Q_{L - 2r}} \mathrm{metricPullbackDefect}(g(x), D\Phi(x))\,\sqrt{\det g(x)}\,dx
       \;\le\; 6(\sqrt{3} + 1)^2\bigl(\mathrm{Vol}(Q_L, g) - L^3\bigr) + \eta.$$
   - `gromov_flat_filling_approx_isometry_lipschitz_3D`: specialization to `Vol(Q_L, g) = L³`.
   - `gromov_flat_filling_lipschitz_3D_capstone`: bundles minimality, quantitative stability,
     approximate `C²` isometries, and a non-vacuous Euclidean cube witness.

### Honest Scope
- Proves Gromov (1983) / Burago–Ivanov (2010) flat filling-volume minimality `L³ ≤ Vol(Q_L, g)`
  and quantitative intrinsic `L²` stability via explicit `C²` smoothed McShane maps directly from
  the boundary distance dominance `‖p - q‖ ≤ d_g(p, q)` with zero `C²` hypothesis on `mcshaneExt`.
- Passing from the sequence of `η`-approximate `C²` isometries to an exact global `C¹` isometry
  in the equality case `Vol(Q_L, g) = L³` (Arzelà–Ascoli + Reshetnyak / Myers–Steenrod) is left
  as subsequent work; the `C²` equality case itself is already in `AH48`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix MatrixOrder

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

/-! ## Section 1: Closed Cubes, Smooth `C²` Collar Cutoff & Uniform Metric Bounds -/

section CollarCutoffAndMetricBounds

/-- Centered closed 3D cube `[-a/2, a/2]³ ⊆ ℝ³`. -/
def closedBox3 (a : ℝ) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, -a / 2 ≤ x j ∧ x j ≤ a / 2}

private theorem stdBasis3_apply_ah66 (j : Fin 3) :
    stdBasis3 j = EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [stdBasis3, EuclideanSpace.basisFun_apply]

private theorem inner_stdBasis3_eq (j : Fin 3) (x : R3) : ⟪stdBasis3 j, x⟫ = x j := by
  rw [stdBasis3_apply_ah66]
  simp [EuclideanSpace.inner_single_left]

private theorem boxSetND_subset_closedBox3 (a : ℝ) :
    boxSetND stdBasis3 a ⊆ closedBox3 a := by
  intro x hx j
  have hj := hx j
  rw [inner_stdBasis3_eq] at hj
  exact ⟨hj.1.le, hj.2⟩

private theorem boxSetND_mono_length {a b : ℝ} (hab : a ≤ b) :
    boxSetND stdBasis3 a ⊆ boxSetND stdBasis3 b := by
  intro x hx j
  have hj := hx j
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

private theorem closedBox3_mono {a b : ℝ} (hab : a ≤ b) :
    closedBox3 a ⊆ closedBox3 b := fun _ hx j =>
  ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

private theorem isClosed_closedBox3 (a : ℝ) : IsClosed (closedBox3 a) := by
  have heq : closedBox3 a =
      ⋂ j : Fin 3, (fun x : R3 => x j) ⁻¹' Set.Icc (-a / 2) (a / 2) := by
    ext x; simp [closedBox3]
  rw [heq]
  exact isClosed_iInter fun j =>
    isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

theorem isCompact_closedBox3 (a : ℝ) : IsCompact (closedBox3 a) := by
  have himg : closedBox3 a =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ''
        Set.univ.pi (fun _ : Fin 3 => Set.Icc (-a / 2) (a / 2)) := by
    ext x
    constructor
    · intro hx
      refine ⟨x.ofLp, fun j _ => hx j, rfl⟩
    · rintro ⟨v, hv, rfl⟩ j
      exact hv j (Set.mem_univ j)
  rw [himg]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

private theorem closedBox3_nonempty {a : ℝ} (ha : 0 ≤ a) : (closedBox3 a).Nonempty :=
  ⟨0, fun j => by simp only [PiLp.zero_apply]; constructor <;> linarith⟩

private theorem volume_boxSetND_stdBasis3 {a : ℝ} (ha : 0 ≤ a) :
    volume (boxSetND stdBasis3 a) = ENNReal.ofReal (a ^ 3) := by
  have hpre : boxCoordEquiv stdBasis3 ⁻¹' boxSetND stdBasis3 a = boxCube 3 a := by
    ext v
    simp only [Set.mem_preimage, boxSetND, boxCube, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    rw [boxCoordEquiv_inner]
  rw [← (measurePreserving_boxCoordEquiv stdBasis3).measure_preimage
    (measurableSet_boxSetND stdBasis3 a).nullMeasurableSet, hpre, volume_boxCube 3 ha]

/-- Compact thickening: whenever `closedBox3 L ⊆ interior Ω`, there exists `δ_Ω > 0` such that
`closedBox3 (L + 4 * δ_Ω) ⊆ Ω`. -/
theorem exists_thickening_closedBox3 {L : ℝ} (hL : 0 < L) {Ω : Set R3}
    (hQ_sub_int : closedBox3 L ⊆ interior Ω) :
    ∃ δ_Ω : ℝ, 0 < δ_Ω ∧ closedBox3 (L + 4 * δ_Ω) ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBox3 L).exists_thickening_subset_open isOpen_interior hQ_sub_int
  refine ⟨δ / 4, by positivity, fun x hx => interior_subset (hthick ?_)⟩
  rw [Metric.mem_thickening_iff]
  let y : R3 := WithLp.toLp 2 fun j : Fin 3 => max (-L / 2) (min (L / 2) (x j))
  have hy_mem : y ∈ closedBox3 L := fun j => by
    change -L / 2 ≤ max (-L / 2) (min (L / 2) (x j)) ∧
      max (-L / 2) (min (L / 2) (x j)) ≤ L / 2
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨y, hy_mem, ?_⟩
  rw [dist_eq_norm]
  have hcoord : ∀ j : Fin 3, |x j - y j| ≤ δ / 2 := fun j => by
    have hxj := hx j
    change |x j - max (-L / 2) (min (L / 2) (x j))| ≤ δ / 2
    have hlo : -L / 2 - δ / 2 ≤ x j := by linarith [hxj.1]
    have hhi : x j ≤ L / 2 + δ / 2 := by linarith [hxj.2]
    by_cases h1 : x j < -L / 2
    · have hmin : min (L / 2) (x j) = x j := min_eq_right (by linarith)
      rw [hmin, max_eq_left h1.le, abs_of_nonpos (by linarith)]
      linarith
    · push Not at h1
      by_cases h2 : L / 2 < x j
      · have hmin : min (L / 2) (x j) = L / 2 := min_eq_left h2.le
        rw [hmin, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · push Not at h2
        have hmin : min (L / 2) (x j) = x j := min_eq_right h2
        rw [hmin, max_eq_right h1, sub_self, abs_zero]
        positivity
  have hsq : ‖x - y‖ ^ 2 ≤ 3 * (δ / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin 3, ‖(x - y) j‖ ^ 2 ≤ ∑ _j : Fin 3, (δ / 2) ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hlt : ‖x - y‖ ^ 2 < δ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (x - y)]

/-- Reference smooth 1D bump centered at `0` with inner radius `1/4` and outer radius `1/2`. -/
noncomputable def collarUnitBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem integral_collarUnitBump1D_ge_half :
    (1 / 2 : ℝ) ≤ ∫ s in (-1 : ℝ)..1, collarUnitBump1D s := by
  have hcont : Continuous (collarUnitBump1D : ℝ → ℝ) := collarUnitBump1D.continuous
  have h1 : (1 / 2 : ℝ) ≤ ∫ s in (-1 / 4 : ℝ)..(1 / 4), collarUnitBump1D s := by
    have hcongr : ∫ s in (-1 / 4 : ℝ)..(1 / 4), collarUnitBump1D s =
        ∫ _s in (-1 / 4 : ℝ)..(1 / 4), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)] at hs
      refine collarUnitBump1D.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by change -(1 / 4 : ℝ) ≤ s; linarith [hs.1],
        by change s ≤ (1 / 4 : ℝ); linarith [hs.2]⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; norm_num
  have h2 : ∫ s in (-1 / 4 : ℝ)..(1 / 4), collarUnitBump1D s ≤
      ∫ s in (-1 : ℝ)..1, collarUnitBump1D s := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact setIntegral_mono_set hcont.integrableOn_Ioc
      (Eventually.of_forall fun _ => collarUnitBump1D.nonneg)
      (Eventually.of_forall fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  linarith

private theorem integral_collarUnitBump1D_pos :
    0 < ∫ s in (-1 : ℝ)..1, collarUnitBump1D s := by
  linarith [integral_collarUnitBump1D_ge_half]

/-- Smooth 1D step function: `0` on `(-∞, -1/2]`, `1` on `[1/2, ∞)`, `0 ≤ collarStep1D t ≤ 1`,
and `|deriv collarStep1D t| ≤ 2`. -/
noncomputable def collarStep1D (t : ℝ) : ℝ :=
  (∫ s in (-1 : ℝ)..1, collarUnitBump1D s)⁻¹ * ∫ s in (-1 : ℝ)..t, collarUnitBump1D s

private theorem hasDerivAt_collarStep1D (t : ℝ) :
    HasDerivAt collarStep1D
      ((∫ s in (-1 : ℝ)..1, collarUnitBump1D s)⁻¹ * collarUnitBump1D t) t := by
  unfold collarStep1D
  have hd : HasDerivAt (fun x => ∫ s in (-1 : ℝ)..x, collarUnitBump1D s)
      (collarUnitBump1D t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (collarUnitBump1D.continuous.intervalIntegrable (-1) t)
      (collarUnitBump1D.continuous.stronglyMeasurableAtFilter _ _)
      collarUnitBump1D.continuous.continuousAt
  exact hd.const_mul _

theorem contDiff_collarStep1D : ContDiff ℝ 2 collarStep1D := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_collarStep1D t).differentiableAt, by simp, ?_⟩
  have heq : deriv collarStep1D =
      fun t => (∫ s in (-1 : ℝ)..1, collarUnitBump1D s)⁻¹ * collarUnitBump1D t :=
    funext fun t => (hasDerivAt_collarStep1D t).deriv
  rw [heq]
  exact contDiff_const.mul (collarUnitBump1D.contDiff (n := 1))

theorem collarStep1D_eq_zero_of_le {t : ℝ} (ht : t ≤ -1 / 2) : collarStep1D t = 0 := by
  unfold collarStep1D
  have h0 : ∫ s in (-1 : ℝ)..t, collarUnitBump1D s = 0 := by
    have hcongr : ∫ s in (-1 : ℝ)..t, collarUnitBump1D s = ∫ _s in (-1 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      refine collarUnitBump1D.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      rcases Set.mem_uIcc.mp hs with ⟨_, hst⟩ | ⟨_, hs1⟩
      · have : s ≤ -1 / 2 := le_trans hst ht
        rw [abs_of_nonpos (by linarith)]; change (1 / 2 : ℝ) ≤ -s; linarith
      · rw [abs_of_nonpos (by linarith)]; change (1 / 2 : ℝ) ≤ -s; linarith
    rw [hcongr, intervalIntegral.integral_zero]
  rw [h0, mul_zero]

theorem collarStep1D_eq_one_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : collarStep1D t = 1 := by
  unfold collarStep1D
  have hsplit : ∫ s in (-1 : ℝ)..t, collarUnitBump1D s =
      (∫ s in (-1 : ℝ)..1, collarUnitBump1D s) + ∫ s in (1 : ℝ)..t, collarUnitBump1D s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (collarUnitBump1D.continuous.intervalIntegrable (-1) 1)
      (collarUnitBump1D.continuous.intervalIntegrable 1 t)).symm
  have htail : ∫ s in (1 : ℝ)..t, collarUnitBump1D s = 0 := by
    have hcongr : ∫ s in (1 : ℝ)..t, collarUnitBump1D s = ∫ _s in (1 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      refine collarUnitBump1D.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      rcases Set.mem_uIcc.mp hs with ⟨h1s, _⟩ | ⟨hts, _⟩
      · rw [abs_of_nonneg (by linarith)]; change (1 / 2 : ℝ) ≤ s; linarith
      · have : 1 / 2 ≤ s := le_trans ht hts
        rw [abs_of_nonneg (by linarith)]; change (1 / 2 : ℝ) ≤ s; linarith
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hsplit, htail, add_zero, inv_mul_cancel₀ integral_collarUnitBump1D_pos.ne']

theorem collarStep1D_bounds (t : ℝ) : 0 ≤ collarStep1D t ∧ collarStep1D t ≤ 1 := by
  by_cases h1 : t ≤ -1 / 2
  · rw [collarStep1D_eq_zero_of_le h1]; norm_num
  · by_cases h2 : 1 / 2 ≤ t
    · rw [collarStep1D_eq_one_of_ge h2]; norm_num
    · push Not at h1 h2
      have hpos := integral_collarUnitBump1D_pos
      unfold collarStep1D
      have hge0 : 0 ≤ ∫ s in (-1 : ℝ)..t, collarUnitBump1D s :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => collarUnitBump1D.nonneg
      have hle1 : ∫ s in (-1 : ℝ)..t, collarUnitBump1D s ≤
          ∫ s in (-1 : ℝ)..1, collarUnitBump1D s := by
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact setIntegral_mono_set collarUnitBump1D.continuous.integrableOn_Ioc
          (Eventually.of_forall fun _ => collarUnitBump1D.nonneg)
          (Eventually.of_forall fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
      exact ⟨mul_nonneg (inv_nonneg.mpr hpos.le) hge0,
        (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hpos.le)).trans_eq
          (inv_mul_cancel₀ hpos.ne')⟩

theorem abs_deriv_collarStep1D_le (t : ℝ) : |deriv collarStep1D t| ≤ 2 := by
  rw [(hasDerivAt_collarStep1D t).deriv]
  have hI := integral_collarUnitBump1D_ge_half
  have hI_pos := integral_collarUnitBump1D_pos
  have hinv_le : (∫ s in (-1 : ℝ)..1, collarUnitBump1D s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hI_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hb_nn : 0 ≤ collarUnitBump1D t := collarUnitBump1D.nonneg
  have hb_le : collarUnitBump1D t ≤ 1 := collarUnitBump1D.le_one
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hI_pos.le) hb_nn)]
  nlinarith

/-- Smooth 1D collar cutoff on `[-L/2, L/2]`: vanishes for `|t| ≥ L/2`, equals `1` on
`[-L/2 + r, L/2 - r]`, lies in `[0, 1]`, and has `|deriv (collarBeta L r) t| ≤ 4 / r`. -/
noncomputable def collarBeta (L r t : ℝ) : ℝ :=
  collarStep1D ((t - (-L / 2 + r / 2)) / r) * collarStep1D (((L / 2 - r / 2) - t) / r)

theorem contDiff_collarBeta (L r : ℝ) : ContDiff ℝ 2 (collarBeta L r) := by
  unfold collarBeta
  have h1 : ContDiff ℝ 2 (fun t : ℝ => (t - (-L / 2 + r / 2)) / r) :=
    (contDiff_id.sub contDiff_const).div_const r
  have h2 : ContDiff ℝ 2 (fun t : ℝ => ((L / 2 - r / 2) - t) / r) :=
    (contDiff_const.sub contDiff_id).div_const r
  exact (contDiff_collarStep1D.comp h1).mul (contDiff_collarStep1D.comp h2)

theorem collarBeta_bounds (L r t : ℝ) : 0 ≤ collarBeta L r t ∧ collarBeta L r t ≤ 1 := by
  unfold collarBeta
  have h1 := collarStep1D_bounds ((t - (-L / 2 + r / 2)) / r)
  have h2 := collarStep1D_bounds (((L / 2 - r / 2) - t) / r)
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

theorem collarBeta_eq_zero_of_le {L r t : ℝ} (hr : 0 < r) (ht : t ≤ -L / 2) :
    collarBeta L r t = 0 := by
  unfold collarBeta
  have harg : (t - (-L / 2 + r / 2)) / r ≤ -1 / 2 := by
    rw [div_le_iff₀ hr]; linarith
  rw [collarStep1D_eq_zero_of_le harg, zero_mul]

theorem collarBeta_eq_zero_of_ge {L r t : ℝ} (hr : 0 < r) (ht : L / 2 ≤ t) :
    collarBeta L r t = 0 := by
  unfold collarBeta
  have harg : ((L / 2 - r / 2) - t) / r ≤ -1 / 2 := by
    rw [div_le_iff₀ hr]; linarith
  rw [collarStep1D_eq_zero_of_le harg, mul_zero]

theorem collarBeta_eq_one_of_inner {L r t : ℝ} (hr : 0 < r)
    (hlo : -L / 2 + r ≤ t) (hhi : t ≤ L / 2 - r) :
    collarBeta L r t = 1 := by
  unfold collarBeta
  have h1 : 1 / 2 ≤ (t - (-L / 2 + r / 2)) / r := by
    rw [le_div_iff₀ hr]; linarith
  have h2 : 1 / 2 ≤ ((L / 2 - r / 2) - t) / r := by
    rw [le_div_iff₀ hr]; linarith
  rw [collarStep1D_eq_one_of_ge h1, collarStep1D_eq_one_of_ge h2, mul_one]

theorem abs_deriv_collarBeta_le {L r : ℝ} (hr : 0 < r) (t : ℝ) :
    |deriv (collarBeta L r) t| ≤ 4 / r := by
  let a1 : ℝ := (t - (-L / 2 + r / 2)) / r
  let a2 : ℝ := ((L / 2 - r / 2) - t) / r
  have hd1 : HasDerivAt (fun s : ℝ => collarStep1D ((s - (-L / 2 + r / 2)) / r))
      (deriv collarStep1D a1 * (1 / r)) t := by
    have hi : HasDerivAt (fun s : ℝ => (s - (-L / 2 + r / 2)) / r) (1 / r) t :=
      ((hasDerivAt_id t).sub_const _).div_const r
    have hs : HasDerivAt collarStep1D (deriv collarStep1D a1) a1 :=
      (hasDerivAt_collarStep1D a1).differentiableAt.hasDerivAt
    have hcomp := hs.comp t hi
    exact hcomp
  have hd2 : HasDerivAt (fun s : ℝ => collarStep1D (((L / 2 - r / 2) - s) / r))
      (deriv collarStep1D a2 * (-1 / r)) t := by
    have hi : HasDerivAt (fun s : ℝ => ((L / 2 - r / 2) - s) / r) (-1 / r) t := by
      have hsub : HasDerivAt (fun s : ℝ => (L / 2 - r / 2) - s) (-1) t :=
        (hasDerivAt_id t).const_sub _
      exact hsub.div_const r
    have hs : HasDerivAt collarStep1D (deriv collarStep1D a2) a2 :=
      (hasDerivAt_collarStep1D a2).differentiableAt.hasDerivAt
    have hcomp := hs.comp t hi
    exact hcomp
  have hd := hd1.mul hd2
  change HasDerivAt (collarBeta L r) _ t at hd
  rw [hd.deriv]
  have hb1 := collarStep1D_bounds a1
  have hb2 := collarStep1D_bounds a2
  have ha1 := abs_deriv_collarStep1D_le a1
  have ha2 := abs_deriv_collarStep1D_le a2
  have hr_pos : 0 < r := hr
  calc |deriv collarStep1D a1 * (1 / r) * collarStep1D a2 +
          collarStep1D a1 * (deriv collarStep1D a2 * (-1 / r))|
      ≤ |deriv collarStep1D a1 * (1 / r) * collarStep1D a2| +
        |collarStep1D a1 * (deriv collarStep1D a2 * (-1 / r))| := abs_add_le _ _
    _ = |deriv collarStep1D a1| * (1 / r) * collarStep1D a2 +
        collarStep1D a1 * (|deriv collarStep1D a2| * (1 / r)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hr_pos),
            abs_of_nonneg hb1.1, abs_of_nonneg hb2.1,
            show |-1 / r| = 1 / r by rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hr_pos)]]
    _ ≤ 2 * (1 / r) * 1 + 1 * (2 * (1 / r)) := by
          have hinv_nn : 0 ≤ 1 / r := by positivity
          have t1 : |deriv collarStep1D a1| * (1 / r) * collarStep1D a2 ≤ 2 * (1 / r) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha1 hinv_nn) hb2.2 hb2.1 (by positivity)
          have t2 : collarStep1D a1 * (|deriv collarStep1D a2| * (1 / r)) ≤ 1 * (2 * (1 / r)) :=
            mul_le_mul hb1.2 (mul_le_mul_of_nonneg_right ha2 hinv_nn) (by positivity) zero_le_one
          linarith
    _ = 4 / r := by ring

/-- 3D tensor-product `C²` collar cutoff `χ_r(x) = β_r(x₀) β_r(x₁) β_r(x₂)`. -/
noncomputable def collarChi (L r : ℝ) (x : R3) : ℝ :=
  collarBeta L r (x 0) * collarBeta L r (x 1) * collarBeta L r (x 2)

theorem contDiff_collarChi (L r : ℝ) : ContDiff ℝ 2 (collarChi L r) := by
  unfold collarChi
  have hc : ∀ m : Fin 3, ContDiff ℝ 2 (fun x : R3 => collarBeta L r (x m)) := fun m =>
    (contDiff_collarBeta L r).comp (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
  exact ((hc 0).mul (hc 1)).mul (hc 2)

theorem collarChi_bounds (L r : ℝ) (x : R3) : 0 ≤ collarChi L r x ∧ collarChi L r x ≤ 1 := by
  unfold collarChi
  have h0 := collarBeta_bounds L r (x 0)
  have h1 := collarBeta_bounds L r (x 1)
  have h2 := collarBeta_bounds L r (x 2)
  have h01 : 0 ≤ collarBeta L r (x 0) * collarBeta L r (x 1) ∧
      collarBeta L r (x 0) * collarBeta L r (x 1) ≤ 1 := ⟨mul_nonneg h0.1 h1.1, by nlinarith⟩
  exact ⟨mul_nonneg h01.1 h2.1, by nlinarith⟩

theorem collarChi_eq_zero_of_face {L r : ℝ} (hr : 0 < r) (j : Fin 3) {x : R3}
    (hx : x j ≤ -L / 2 ∨ L / 2 ≤ x j) : collarChi L r x = 0 := by
  have hzero : collarBeta L r (x j) = 0 := by
    rcases hx with hlo | hhi
    · exact collarBeta_eq_zero_of_le hr hlo
    · exact collarBeta_eq_zero_of_ge hr hhi
  unfold collarChi
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · rw [hzero, zero_mul, zero_mul]
  · rw [hzero, mul_zero, zero_mul]
  · rw [hzero, mul_zero]

theorem collarChi_eq_one_on_inner {L r : ℝ} (hr : 0 < r) {x : R3}
    (hx : x ∈ closedBox3 (L - 2 * r)) : collarChi L r x = 1 := by
  have hm : ∀ m : Fin 3, collarBeta L r (x m) = 1 := fun m => by
    have hxm := hx m
    exact collarBeta_eq_one_of_inner hr (by linarith [hxm.1]) (by linarith [hxm.2])
  unfold collarChi
  rw [hm 0, hm 1, hm 2, mul_one, mul_one]

theorem abs_fderiv_collarChi_basis_le {L r : ℝ} (hr : 0 < r) (x : R3) (j : Fin 3) :
    |fderiv ℝ (collarChi L r) x (EuclideanSpace.single j 1)| ≤ 4 / r := by
  have hline : HasDerivAt (fun t : ℝ => collarChi L r (x + t • EuclideanSpace.single j 1))
      (fderiv ℝ (collarChi L r) x (EuclideanSpace.single j 1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hfd : HasFDerivAt (collarChi L r) (fderiv ℝ (collarChi L r) x)
        (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
      simpa using ((contDiff_collarChi L r).differentiable (by norm_num) x).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 h1
  have hdb : ∀ t : ℝ, HasDerivAt (collarBeta L r) (deriv (collarBeta L r) t) t := fun t =>
    ((contDiff_collarBeta L r).differentiable (by norm_num) t).hasDerivAt
  have hb := fun m => collarBeta_bounds L r (x m)
  have hd_le := fun m => abs_deriv_collarBeta_le (L := L) hr (x m)
  have h4 : 0 ≤ 4 / r := by positivity
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · have hder : HasDerivAt
        (fun t : ℝ => collarChi L r (x + t • EuclideanSpace.single (0 : Fin 3) 1))
        (deriv (collarBeta L r) (x 0) * collarBeta L r (x 1) * collarBeta L r (x 2)) 0 := by
      have hfun : (fun t : ℝ => collarChi L r (x + t • EuclideanSpace.single (0 : Fin 3) 1)) =
          fun t => collarBeta L r (x 0 + t) * collarBeta L r (x 1) * collarBeta L r (x 2) := by
        ext t; unfold collarChi; simp
      rw [hfun]
      have h0 : HasDerivAt (fun t : ℝ => collarBeta L r (x 0 + t))
          (deriv (collarBeta L r) (x 0)) 0 := by
        have h := (hdb (x 0 + 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_add (x 0))
        rw [add_zero, mul_one] at h
        exact h
      exact (h0.mul_const _).mul_const _
    rw [hline.unique hder, abs_mul, abs_mul, abs_of_nonneg (hb 1).1, abs_of_nonneg (hb 2).1]
    have h12 : collarBeta L r (x 1) * collarBeta L r (x 2) ≤ 1 := by nlinarith [hb 1, hb 2]
    calc |deriv (collarBeta L r) (x 0)| * collarBeta L r (x 1) * collarBeta L r (x 2)
        = |deriv (collarBeta L r) (x 0)| * (collarBeta L r (x 1) * collarBeta L r (x 2)) := by ring
      _ ≤ (4 / r) * 1 := mul_le_mul (hd_le 0) h12 (mul_nonneg (hb 1).1 (hb 2).1) h4
      _ = 4 / r := mul_one _
  · have hder : HasDerivAt
        (fun t : ℝ => collarChi L r (x + t • EuclideanSpace.single (1 : Fin 3) 1))
        (collarBeta L r (x 0) * deriv (collarBeta L r) (x 1) * collarBeta L r (x 2)) 0 := by
      have hfun : (fun t : ℝ => collarChi L r (x + t • EuclideanSpace.single (1 : Fin 3) 1)) =
          fun t => collarBeta L r (x 0) * collarBeta L r (x 1 + t) * collarBeta L r (x 2) := by
        ext t; unfold collarChi; simp
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => collarBeta L r (x 1 + t))
          (deriv (collarBeta L r) (x 1)) 0 := by
        have h := (hdb (x 1 + 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_add (x 1))
        rw [add_zero, mul_one] at h
        exact h
      exact (h1.const_mul _).mul_const _
    rw [hline.unique hder, abs_mul, abs_mul, abs_of_nonneg (hb 0).1, abs_of_nonneg (hb 2).1]
    have h02 : collarBeta L r (x 0) * collarBeta L r (x 2) ≤ 1 := by nlinarith [hb 0, hb 2]
    calc collarBeta L r (x 0) * |deriv (collarBeta L r) (x 1)| * collarBeta L r (x 2)
        = |deriv (collarBeta L r) (x 1)| * (collarBeta L r (x 0) * collarBeta L r (x 2)) := by ring
      _ ≤ (4 / r) * 1 := mul_le_mul (hd_le 1) h02 (mul_nonneg (hb 0).1 (hb 2).1) h4
      _ = 4 / r := mul_one _
  · have hder : HasDerivAt
        (fun t : ℝ => collarChi L r (x + t • EuclideanSpace.single (2 : Fin 3) 1))
        (collarBeta L r (x 0) * collarBeta L r (x 1) * deriv (collarBeta L r) (x 2)) 0 := by
      have hfun : (fun t : ℝ => collarChi L r (x + t • EuclideanSpace.single (2 : Fin 3) 1)) =
          fun t => collarBeta L r (x 0) * collarBeta L r (x 1) * collarBeta L r (x 2 + t) := by
        ext t; unfold collarChi; simp
      rw [hfun]
      have h2 : HasDerivAt (fun t : ℝ => collarBeta L r (x 2 + t))
          (deriv (collarBeta L r) (x 2)) 0 := by
        have h := (hdb (x 2 + 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_add (x 2))
        rw [add_zero, mul_one] at h
        exact h
      exact h2.const_mul _
    rw [hline.unique hder, abs_mul, abs_mul, abs_of_nonneg (hb 0).1, abs_of_nonneg (hb 1).1]
    have h01 : collarBeta L r (x 0) * collarBeta L r (x 1) ≤ 1 := by nlinarith [hb 0, hb 1]
    calc collarBeta L r (x 0) * collarBeta L r (x 1) * |deriv (collarBeta L r) (x 2)|
        = |deriv (collarBeta L r) (x 2)| * (collarBeta L r (x 0) * collarBeta L r (x 1)) := by ring
      _ ≤ (4 / r) * 1 := mul_le_mul (hd_le 2) h01 (mul_nonneg (hb 0).1 (hb 1).1) h4
      _ = 4 / r := mul_one _

private theorem continuous_finsetSum_ah66 {α ι β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Uniform metric upper/lower bounds, straight-line `riemDist` Lipschitz estimate, and uniform
`(1 + ε)` `riemSpeed` continuity modulus on a compact closed cube `closedBox3 M ⊆ Ω`. -/
theorem exists_metric_bounds_closedBox3 {M : ℝ} (hM : 0 < M) {Ω : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef) (hK_sub : closedBox3 M ⊆ Ω) :
    ∃ C_g c_g : ℝ, 0 < C_g ∧ 0 < c_g ∧
      (∀ x ∈ closedBox3 M, ∀ v : R3, riemSpeed g x v ≤ C_g * ‖v‖) ∧
      (∀ x ∈ closedBox3 M, ∀ v : R3,
        c_g * ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((g x).mulVec v.ofLp)) ∧
      (∀ a ∈ closedBox3 M, ∀ b ∈ closedBox3 M, riemDist Ω g a b ≤ C_g * ‖a - b‖) ∧
      (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ x ∈ closedBox3 M, ∀ z ∈ closedBox3 M, ‖z - x‖ < ρ → ∀ v : R3,
          riemSpeed g z v ≤ (1 + ε) * riemSpeed g x v) := by
  have hK_comp : IsCompact (closedBox3 M) := isCompact_closedBox3 M
  have hK_ne : (closedBox3 M).Nonempty := closedBox3_nonempty hM.le
  -- Upper bound via `∑ i, ∑ j, |g x i j|` on compact `closedBox3 M`.
  have hsum_cont : Continuous (fun x : R3 => ∑ i : Fin 3, ∑ j : Fin 3, |g x i j|) := by
    have hent : ∀ i j : Fin 3, Continuous (fun x : R3 => |g x i j|) := fun i j =>
      continuous_abs.comp ((continuous_apply_apply i j).comp hg_cont)
    exact continuous_finsetSum_ah66 _ _ fun i _ => continuous_finsetSum_ah66 _ _ fun j _ => hent i j
  obtain ⟨x_max, -, hx_max⟩ := hK_comp.exists_isMaxOn hK_ne hsum_cont.continuousOn
  let B_g : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |g x_max i j|
  have hBg_nn : 0 ≤ B_g :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C_g : ℝ := Real.sqrt (B_g + 1)
  have hCg_pos : 0 < C_g := Real.sqrt_pos.mpr (by linarith)
  have hquad_le : ∀ x ∈ closedBox3 M, ∀ v : R3,
      dotProduct v.ofLp ((g x).mulVec v.ofLp) ≤ C_g ^ 2 * ‖v‖ ^ 2 := fun x hx v => by
    have hsum_le : ∑ i : Fin 3, ∑ j : Fin 3, |g x i j| ≤ B_g := hx_max hx
    have hdot_le : dotProduct v.ofLp ((g x).mulVec v.ofLp) ≤
        (∑ i : Fin 3, ∑ j : Fin 3, |g x i j|) * ‖v‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hvi : |v i| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hvj : |v j| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
      calc v i * (g x i j * v j)
          ≤ |v i * (g x i j * v j)| := le_abs_self _
        _ = |g x i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
        _ ≤ |g x i j| * (‖v‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
        _ = |g x i j| * ‖v‖ ^ 2 := by ring
    have hCg2 : C_g ^ 2 = B_g + 1 := Real.sq_sqrt (by linarith)
    rw [hCg2]
    nlinarith [sq_nonneg ‖v‖]
  have hspd_upper : ∀ x ∈ closedBox3 M, ∀ v : R3, riemSpeed g x v ≤ C_g * ‖v‖ := fun x hx v => by
    unfold riemSpeed
    calc Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))
        ≤ Real.sqrt (C_g ^ 2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (hquad_le x hx v)
      _ = C_g * ‖v‖ := by
          rw [Real.sqrt_mul (sq_nonneg C_g), Real.sqrt_sq hCg_pos.le,
            Real.sqrt_sq (norm_nonneg v)]
  -- Uniform lower bound via compact `closedBox3 M ×ˢ sphere 0 1`.
  have hS_comp : IsCompact (closedBox3 M ×ˢ Metric.sphere (0 : R3) 1) :=
    hK_comp.prod (isCompact_sphere (0 : R3) 1)
  have hS_ne : (closedBox3 M ×ˢ Metric.sphere (0 : R3) 1).Nonempty := by
    refine ⟨(0, stdBasis3 0), closedBox3_nonempty hM.le |>.some_mem |> fun _ => ?_, ?_⟩
    · intro j; simp only [PiLp.zero_apply]; constructor <;> linarith
    · rw [Metric.mem_sphere, dist_zero_right, stdBasis3.orthonormal.1 0]
  have hq_cont : Continuous (fun p : R3 × R3 => dotProduct p.2.ofLp ((g p.1).mulVec p.2.ofLp)) := by
    have heq : (fun p : R3 × R3 => dotProduct p.2.ofLp ((g p.1).mulVec p.2.ofLp)) =
        fun p => ∑ i : Fin 3, ∑ j : Fin 3, p.2 i * (g p.1 i j * p.2 j) := by
      ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    refine continuous_finsetSum_ah66 _ _ fun i _ => continuous_finsetSum_ah66 _ _ fun j _ => ?_
    have hi : Continuous (fun p : R3 × R3 => p.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
    have hj : Continuous (fun p : R3 × R3 => p.2 j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
    have hij : Continuous (fun p : R3 × R3 => g p.1 i j) :=
      (continuous_apply_apply i j).comp (hg_cont.comp continuous_fst)
    exact hi.mul (hij.mul hj)
  obtain ⟨⟨x_min, u_min⟩, hmin_mem, hmin_le⟩ :=
    hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
  let c_g : ℝ := dotProduct u_min.ofLp ((g x_min).mulVec u_min.ofLp)
  have hcg_pos : 0 < c_g := by
    have hu_norm : ‖u_min‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hmin_mem.2
    let uvec : Fin 3 → ℝ := fun i => u_min i
    have hu_ne : uvec ≠ 0 := by
      intro h0
      have h1 : u_min = 0 := by ext i; exact congrFun h0 i
      rw [h1, norm_zero] at hu_norm
      norm_num at hu_norm
    have hpos := (hg_pd x_min).dotProduct_mulVec_pos hu_ne
    simpa [c_g, uvec, star_trivial] using hpos
  have hquad_lower : ∀ x ∈ closedBox3 M, ∀ v : R3,
      c_g * ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((g x).mulVec v.ofLp) := fun x hx v => by
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : R3 := ‖v‖⁻¹ • v
      have hu_mem : (x, u) ∈ closedBox3 M ×ˢ Metric.sphere (0 : R3) 1 := by
        refine ⟨hx, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
      have hcu : c_g ≤ dotProduct u.ofLp ((g x).mulVec u.ofLp) := hmin_le hu_mem
      have hscale : dotProduct u.ofLp ((g x).mulVec u.ofLp) =
          (‖v‖⁻¹) ^ 2 * dotProduct v.ofLp ((g x).mulVec v.ofLp) := by
        have hu_of : u.ofLp = ‖v‖⁻¹ • v.ofLp := rfl
        rw [hu_of, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale] at hcu
      have hmul := mul_le_mul_of_nonneg_right hcu (sq_nonneg ‖v‖)
      have hcancel : (‖v‖⁻¹) ^ 2 * dotProduct v.ofLp ((g x).mulVec v.ofLp) * ‖v‖ ^ 2 =
          dotProduct v.ofLp ((g x).mulVec v.ofLp) := by
        field_simp [hvn.ne']
      linarith
  -- Straight-line `riemDist` bound on convex `closedBox3 M ⊆ Ω`.
  have hdist_le : ∀ a ∈ closedBox3 M, ∀ b ∈ closedBox3 M,
      riemDist Ω g a b ≤ C_g * ‖a - b‖ := fun a ha b hb => by
    let γ : ℝ → R3 := fun t => a + t • (b - a)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closedBox3 M := fun t ht j => by
      have ha_j := ha j
      have hb_j := hb j
      change -M / 2 ≤ a j + t * (b j - a j) ∧ a j + t * (b j - a j) ≤ M / 2
      have h1 : a j + t * (b j - a j) = (1 - t) * a j + t * b j := by ring
      rw [h1]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hγ_adm : AdmissibleCurve Ω a b γ := by
      refine ⟨by simp [γ], by simp [γ], fun t ht => hK_sub (hγ_mem t ht),
        contDiff_const.add (contDiff_id.smul contDiff_const)⟩
    have hriem_le : riemDist Ω g a b ≤ riemCurveLen g γ 0 1 :=
      csInf_le ⟨0, by
        rintro _ ⟨c, -, rfl⟩
        exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _⟩
        ⟨γ, hγ_adm, rfl⟩
    have hdγ : ∀ t : ℝ, deriv γ t = b - a := fun t => by
      have h1 : HasDerivAt γ (b - a) t := by
        have h0 := ((hasDerivAt_id t).smul_const (b - a)).const_add a
        rwa [one_smul] at h0
      exact h1.deriv
    have hlen_le : riemCurveLen g γ 0 1 ≤ C_g * ‖a - b‖ := by
      unfold riemCurveLen
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          riemSpeed g (γ t) (deriv γ t) ≤ C_g * ‖a - b‖ := fun t ht => by
        rw [hdγ t]
        have hle := hspd_upper (γ t) (hγ_mem t ht) (b - a)
        rwa [norm_sub_rev] at hle
      have hmono : ∫ t in (0 : ℝ)..1, riemSpeed g (γ t) (deriv γ t) ≤
          ∫ _t in (0 : ℝ)..1, C_g * ‖a - b‖ := by
        by_cases hint : IntervalIntegrable (fun t => riemSpeed g (γ t) (deriv γ t)) volume 0 1
        · exact intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hpt
        · rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul, one_mul]
          positivity
      simpa using hmono
    exact hriem_le.trans hlen_le
  -- Uniform `(1 + ε)` `riemSpeed` continuity modulus via `UniformContinuousOn` on compact `K`.
  have hmod : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ closedBox3 M, ∀ z ∈ closedBox3 M, ‖z - x‖ < ρ → ∀ v : R3,
        riemSpeed g z v ≤ (1 + ε) * riemSpeed g x v := by
    intro ε hε
    have hent_uc : ∀ i j : Fin 3, UniformContinuousOn (fun x : R3 => g x i j) (closedBox3 M) :=
      fun i j => hK_comp.uniformContinuousOn_of_continuous
        ((continuous_apply_apply i j).comp hg_cont).continuousOn
    have hδ_ij : ∀ i j : Fin 3, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ x ∈ closedBox3 M, ∀ z ∈ closedBox3 M, dist z x < ρ →
          |g z i j - g x i j| < (ε * c_g) / 9 := fun i j => by
      have h := Metric.uniformContinuousOn_iff.mp (hent_uc i j) ((ε * c_g) / 9) (by positivity)
      obtain ⟨ρ, hρ, hspec⟩ := h
      exact ⟨ρ, hρ, fun x hx z hz hdz => by simpa [Real.dist_eq] using hspec z hz x hx hdz⟩
    choose ρmat hρ_pos hρ_spec using hδ_ij
    let S3 : Finset (Fin 3 × Fin 3) := Finset.univ.product (Finset.univ : Finset (Fin 3))
    have hS3_ne : S3.Nonempty :=
      Finset.Nonempty.product Finset.univ_nonempty Finset.univ_nonempty
    let ρ : ℝ := S3.inf' hS3_ne (fun p => ρmat p.1 p.2)
    have hρ_gt : 0 < ρ := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact hρ_pos p.1 p.2
    refine ⟨ρ, hρ_gt, fun x hx z hz hzx v => ?_⟩
    have hsum_diff : ∑ i : Fin 3, ∑ j : Fin 3, |g z i j - g x i j| ≤ ε * c_g := by
      have hlt : ∀ i j : Fin 3, |g z i j - g x i j| ≤ (ε * c_g) / 9 := fun i j => by
        have hmem : (i, j) ∈ S3 := Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
        have hρ_le : ρ ≤ ρmat i j := Finset.inf'_le (fun p : Fin 3 × Fin 3 => ρmat p.1 p.2) hmem
        exact (hρ_spec i j x hx z hz (by rw [dist_eq_norm]; exact lt_of_lt_of_le hzx hρ_le)).le
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hlt i j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    have hq_diff : dotProduct v.ofLp ((g z).mulVec v.ofLp) -
        dotProduct v.ofLp ((g x).mulVec v.ofLp) ≤
        (∑ i : Fin 3, ∑ j : Fin 3, |g z i j - g x i j|) * ‖v‖ ^ 2 := by
      have hsub : dotProduct v.ofLp ((g z).mulVec v.ofLp) -
          dotProduct v.ofLp ((g x).mulVec v.ofLp) =
          ∑ i : Fin 3, ∑ j : Fin 3, v i * ((g z i j - g x i j) * v j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
      calc v i * ((g z i j - g x i j) * v j)
          ≤ |v i * ((g z i j - g x i j) * v j)| := le_abs_self _
        _ = |g z i j - g x i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
        _ ≤ |g z i j - g x i j| * (‖v‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
        _ = |g z i j - g x i j| * ‖v‖ ^ 2 := by ring
    have hqx_nn : 0 ≤ dotProduct v.ofLp ((g x).mulVec v.ofLp) := by
      have := (hg_pd x).posSemidef.dotProduct_mulVec_nonneg v.ofLp
      simpa [star_trivial] using this
    have hq_le : dotProduct v.ofLp ((g z).mulVec v.ofLp) ≤
        (1 + ε) ^ 2 * dotProduct v.ofLp ((g x).mulVec v.ofLp) := by
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, |g z i j - g x i j|) * ‖v‖ ^ 2 ≤
          ε * (c_g * ‖v‖ ^ 2) := by
        have h := mul_le_mul_of_nonneg_right hsum_diff (sq_nonneg ‖v‖)
        linarith
      have h2 : ε * (c_g * ‖v‖ ^ 2) ≤ ε * dotProduct v.ofLp ((g x).mulVec v.ofLp) :=
        mul_le_mul_of_nonneg_left (hquad_lower x hx v) hε.le
      nlinarith [mul_nonneg hε.le hqx_nn, mul_nonneg (sq_nonneg ε) hqx_nn]
    unfold riemSpeed
    calc Real.sqrt (dotProduct v.ofLp ((g z).mulVec v.ofLp))
        ≤ Real.sqrt ((1 + ε) ^ 2 * dotProduct v.ofLp ((g x).mulVec v.ofLp)) :=
          Real.sqrt_le_sqrt hq_le
      _ = (1 + ε) * Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp)) := by
          rw [Real.sqrt_mul (sq_nonneg (1 + ε)), Real.sqrt_sq (by linarith)]
  exact ⟨C_g, c_g, hCg_pos, hcg_pos, hspd_upper, hquad_lower, hdist_le, hmod⟩

end CollarCutoffAndMetricBounds

/-! ## Section 2: Mollified McShane Map (`ContDiff ℝ 2` & `(1 + ε)`-`g`-Lipschitz Gradient) -/

section MollifiedMcShane3D

/-- Compact-cube truncation of the `i`-th McShane coordinate extension `mcshaneExt Ω B g (· i)`. -/
noncomputable def mcshaneTruncCoord (Ω B : Set R3) (g : AnisoMatR 3) (M : ℝ) (i : Fin 3) :
    R3 → ℝ :=
  Set.indicator (closedBox3 M) (mcshaneExt Ω B g (fun p => p i))

/-- Mollified 3D McShane map `Φ_h(x) = (mollify3D h (mcshaneTruncCoord i) x)_{i < 3}`. -/
noncomputable def mollifiedMcShaneMap (Ω B : Set R3) (g : AnisoMatR 3) (M h : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun i : Fin 3 => mollify3D h (mcshaneTruncCoord Ω B g M i) x

private theorem mcshaneTruncCoord_meas_and_bdd {M C_g : ℝ} (hM : 0 < M) (hCg : 0 < C_g)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hK_sub : closedBox3 M ⊆ Ω)
    (hB_sub : B ⊆ Ω) (hB_ne : B.Nonempty)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hdist_le : ∀ a ∈ closedBox3 M, ∀ b ∈ closedBox3 M, riemDist Ω g a b ≤ C_g * ‖a - b‖)
    (i : Fin 3) :
    AEStronglyMeasurable (mcshaneTruncCoord Ω B g M i) volume ∧
      ∃ C_bd : ℝ, 0 ≤ C_bd ∧ ∀ z : R3, |mcshaneTruncCoord Ω B g M i z| ≤ C_bd := by
  have hcoord_lip : ∀ p ∈ B, ∀ q ∈ B, q i - p i ≤ riemDist Ω g q p := fun p hp q hq => by
    calc q i - p i ≤ |q i - p i| := le_abs_self _
      _ = ‖(q - p) i‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖q - p‖ := PiLp.norm_apply_le (q - p) i
      _ ≤ riemDist Ω g q p := hdom q hq p hp
  have hcont_on : ContinuousOn (mcshaneExt Ω B g (fun p => p i)) (closedBox3 M) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / C_g, by positivity, fun y hy hdyx => ?_⟩
    rw [Real.dist_eq]
    have h1 := mcshaneExt_lipschitz hg_cont hB_sub hB_ne hconn hcoord_lip (hK_sub hy) (hK_sub hx)
    have h2 := hdist_le y hy x hx
    rw [dist_eq_norm] at hdyx
    have hmul : C_g * ‖y - x‖ < ε := by
      have := mul_lt_mul_of_pos_left hdyx hCg
      rwa [mul_div_cancel₀ _ hCg.ne'] at this
    linarith
  have hK_meas : MeasurableSet (closedBox3 M) := (isClosed_closedBox3 M).measurableSet
  have hmeas : AEStronglyMeasurable (mcshaneTruncCoord Ω B g M i) volume := by
    unfold mcshaneTruncCoord
    exact (aestronglyMeasurable_indicator_iff hK_meas).mpr
      (hcont_on.aestronglyMeasurable hK_meas)
  obtain ⟨x_m, -, hx_m⟩ := (isCompact_closedBox3 M).exists_isMaxOn
    (closedBox3_nonempty hM.le) (continuous_abs.comp_continuousOn hcont_on)
  let C_bd : ℝ := |mcshaneExt Ω B g (fun p => p i) x_m|
  refine ⟨hmeas, C_bd, abs_nonneg _, fun z => ?_⟩
  unfold mcshaneTruncCoord
  by_cases hz : z ∈ closedBox3 M
  · rw [Set.indicator_of_mem hz]; exact hx_m hz
  · rw [Set.indicator_of_notMem hz, abs_zero]; exact abs_nonneg _

/-- Unconditional `ContDiff ℝ 2` regularity of the mollified McShane map `Φ_h` for every `h > 0`. -/
theorem contDiff_mollifiedMcShaneMap {M C_g h : ℝ} (hM : 0 < M) (hCg : 0 < C_g) (hh : 0 < h)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hK_sub : closedBox3 M ⊆ Ω)
    (hB_sub : B ⊆ Ω) (hB_ne : B.Nonempty)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hdist_le : ∀ a ∈ closedBox3 M, ∀ b ∈ closedBox3 M, riemDist Ω g a b ≤ C_g * ‖a - b‖) :
    ContDiff ℝ 2 (mollifiedMcShaneMap Ω B g M h) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 2 (mollify3D h (mcshaneTruncCoord Ω B g M i)) := fun i => by
    obtain ⟨hm, C_bd, hC_nn, hbd⟩ := mcshaneTruncCoord_meas_and_bdd hM hCg hg_cont hK_sub hB_sub
      hB_ne hconn hdom hdist_le i
    exact (contDiff_mollify3D_two hh hC_nn hm hbd).1
  unfold mollifiedMcShaneMap
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcoord)

/-- Directional derivative bound for each mollified McShane coordinate:
`|D(Φ_{h,i})(x) v| ≤ (1 + ε) riemSpeed g x v` for all `x ∈ closedBox3 L` and `v : R3`. -/
theorem mollifiedMcShaneMap_dirDeriv_bound {L δ_Ω C_g ε ρ h : ℝ}
    (hL : 0 < L) (hδ : 0 < δ_Ω) (hCg : 0 < C_g) (hε : 0 < ε) (hρ : 0 < ρ)
    (hh_pos : 0 < h) (hh_δ : Real.sqrt 3 * h < δ_Ω) (hh_ρ : Real.sqrt 3 * h < ρ / 2)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hK_sub : closedBox3 (L + 4 * δ_Ω) ⊆ Ω)
    (hB_sub : B ⊆ Ω) (hB_ne : B.Nonempty)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hdist_le : ∀ a ∈ closedBox3 (L + 4 * δ_Ω), ∀ b ∈ closedBox3 (L + 4 * δ_Ω),
      riemDist Ω g a b ≤ C_g * ‖a - b‖)
    (hmod : ∀ x ∈ closedBox3 (L + 4 * δ_Ω), ∀ z ∈ closedBox3 (L + 4 * δ_Ω),
      ‖z - x‖ < ρ → ∀ v : R3, riemSpeed g z v ≤ (1 + ε) * riemSpeed g x v)
    {x : R3} (hx : x ∈ closedBox3 L) (i : Fin 3) (v : R3) :
    |fderiv ℝ (mollify3D h (mcshaneTruncCoord Ω B g (L + 4 * δ_Ω) i)) x v| ≤
      (1 + ε) * riemSpeed g x v := by
  set M := L + 4 * δ_Ω
  have hM : 0 < M := by dsimp only [M]; linarith
  set f := mcshaneTruncCoord Ω B g M i
  obtain ⟨hf_meas, C_bd, hC_nn, hf_bd⟩ := mcshaneTruncCoord_meas_and_bdd hM hCg hg_cont hK_sub
    hB_sub hB_ne hconn hdom hdist_le i
  have hf_c2 : ContDiff ℝ 2 (mollify3D h f) := (contDiff_mollify3D_two hh_pos hC_nn hf_meas hf_bd).1
  have hcoord_lip : ∀ p ∈ B, ∀ q ∈ B, q i - p i ≤ riemDist Ω g q p := fun p hp q hq => by
    calc q i - p i ≤ |q i - p i| := le_abs_self _
      _ = ‖(q - p) i‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖q - p‖ := PiLp.norm_apply_le (q - p) i
      _ ≤ riemDist Ω g q p := hdom q hq p hp
  -- Step 1: difference quotient bound for all sufficiently small `t > 0`.
  let t_max : ℝ := min δ_Ω (ρ / 2) / (‖v‖ + 1)
  have ht_max_pos : 0 < t_max := by positivity
  have hphi_int : Integrable (polyMollifier3D h) volume := integrable_polyMollifier3D hh_pos
  have hint_shift : ∀ z : R3, Integrable (fun y : R3 => polyMollifier3D h y * f (z - y)) volume :=
    fun z => by
      refine (hphi_int.const_mul C_bd).mono'
        (hphi_int.aestronglyMeasurable.mul (hf_meas.comp_quasiMeasurePreserving
          ((volume : Measure R3).measurePreserving_sub_left z).quasiMeasurePreserving))
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos y)]
      have h1 := mul_le_mul_of_nonneg_left (hf_bd (z - y)) (polyMollifier3D_nonneg hh_pos y)
      linarith
  have hdiff_le : ∀ t : ℝ, 0 < t → t < t_max →
      |t⁻¹ * (mollify3D h f (x + t • v) - mollify3D h f x)| ≤ (1 + ε) * riemSpeed g x v := by
    intro t ht_pos ht_lt
    have htv_lt : t * ‖v‖ < min δ_Ω (ρ / 2) := by
      calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith
        _ < t_max * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht_lt (by positivity)
        _ = min δ_Ω (ρ / 2) := by
            dsimp only [t_max]; field_simp [(by positivity : ‖v‖ + 1 ≠ 0)]
    have htv_δ : t * ‖v‖ < δ_Ω := lt_of_lt_of_le htv_lt (min_le_left _ _)
    have htv_ρ : t * ‖v‖ < ρ / 2 := lt_of_lt_of_le htv_lt (min_le_right _ _)
    have heq_sub : t⁻¹ * (mollify3D h f (x + t • v) - mollify3D h f x) =
        ∫ y : R3, polyMollifier3D h y * (t⁻¹ * (f (x + t • v - y) - f (x - y))) := by
      unfold mollify3D
      rw [← integral_sub (hint_shift (x + t • v)) (hint_shift x), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [heq_sub]
    have hpt : ∀ y : R3,
        ‖polyMollifier3D h y * (t⁻¹ * (f (x + t • v - y) - f (x - y)))‖ ≤
          polyMollifier3D h y * ((1 + ε) * riemSpeed g x v) := by
      intro y
      by_cases hy : Real.sqrt 3 * h < ‖y‖
      · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hy, zero_mul, norm_zero, zero_mul]
      · push Not at hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos y)]
        refine mul_le_mul_of_nonneg_left ?_ (polyMollifier3D_nonneg hh_pos y)
        let γ : ℝ → R3 := fun s => (x - y) + (s * t) • v
        have hγ_dist : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s - x‖ < min (2 * δ_Ω) ρ := fun s hs => by
          have hsub : γ s - x = -y + (s * t) • v := by dsimp only [γ]; abel
          have hnorm : ‖γ s - x‖ ≤ ‖y‖ + s * (t * ‖v‖) := by
            rw [hsub]
            calc ‖-y + (s * t) • v‖ ≤ ‖-y‖ + ‖(s * t) • v‖ := norm_add_le _ _
              _ = ‖y‖ + |s * t| * ‖v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
              _ = ‖y‖ + s * (t * ‖v‖) := by
                  rw [abs_of_nonneg (mul_nonneg hs.1 ht_pos.le), mul_assoc]
          have hst : s * (t * ‖v‖) ≤ t * ‖v‖ := by
            have := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg ht_pos.le (norm_nonneg v))
            linarith
          exact lt_min (by linarith) (by linarith)
        have hγ_K : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ closedBox3 M := fun s hs j => by
          have hdx : |γ s j - x j| < 2 * δ_Ω := by
            calc |γ s j - x j| = ‖(γ s - x) j‖ := by rw [Real.norm_eq_abs]; rfl
              _ ≤ ‖γ s - x‖ := PiLp.norm_apply_le (γ s - x) j
              _ < 2 * δ_Ω := lt_of_lt_of_le (hγ_dist s hs) (min_le_left _ _)
          have hxj := hx j
          have habs := abs_lt.mp hdx
          dsimp only [M]
          exact ⟨by linarith, by linarith⟩
        have h0_K : x - y ∈ closedBox3 M := by
          have h := hγ_K 0 ⟨le_rfl, zero_le_one⟩; simpa [γ] using h
        have h1_K : x + t • v - y ∈ closedBox3 M := by
          have h := hγ_K 1 ⟨zero_le_one, le_rfl⟩
          have heq1 : γ 1 = x + t • v - y := by dsimp only [γ]; rw [one_mul]; abel
          rwa [heq1] at h
        have hf0 : f (x - y) = mcshaneExt Ω B g (fun p => p i) (x - y) :=
          Set.indicator_of_mem h0_K _
        have hf1 : f (x + t • v - y) = mcshaneExt Ω B g (fun p => p i) (x + t • v - y) :=
          Set.indicator_of_mem h1_K _
        rw [hf0, hf1]
        have hγ_adm : AdmissibleCurve Ω (x - y) (x + t • v - y) γ := by
          refine ⟨by simp [γ], by dsimp only [γ]; rw [one_mul]; abel,
            fun s hs => hK_sub (hγ_K s hs),
            contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)⟩
        have hlip := mcshaneExt_lipschitz hg_cont hB_sub hB_ne hconn hcoord_lip
          (hK_sub h1_K) (hK_sub h0_K)
        have hdist : riemDist Ω g (x + t • v - y) (x - y) ≤ riemCurveLen g γ 0 1 := by
          rw [riemDist_symm]
          exact csInf_le ⟨0, by
            rintro _ ⟨c, -, rfl⟩
            exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _⟩
            ⟨γ, hγ_adm, rfl⟩
        have hdγ : ∀ s : ℝ, deriv γ s = t • v := fun s => by
          have h1 : HasDerivAt (fun u : ℝ => u * t) t s := by
            simpa using (hasDerivAt_id s).mul_const t
          exact ((h1.smul_const v).const_add (x - y)).deriv
        have hlen : riemCurveLen g γ 0 1 ≤ t * ((1 + ε) * riemSpeed g x v) := by
          unfold riemCurveLen
          have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
              riemSpeed g (γ s) (deriv γ s) ≤ t * ((1 + ε) * riemSpeed g x v) := fun s hs => by
            rw [hdγ s]
            have hsc : riemSpeed g (γ s) (t • v) = t * riemSpeed g (γ s) v := by
              unfold riemSpeed
              have hq : dotProduct (t • v).ofLp ((g (γ s)).mulVec (t • v).ofLp) =
                  t ^ 2 * dotProduct v.ofLp ((g (γ s)).mulVec v.ofLp) := by
                have h1 : (t • v).ofLp = t • v.ofLp := rfl
                rw [h1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
                  smul_eq_mul, smul_eq_mul]
                ring
              rw [hq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
            rw [hsc]
            have hxm : x ∈ closedBox3 M := closedBox3_mono (by linarith) hx
            have hsp := hmod x hxm (γ s) (hγ_K s hs)
              (lt_of_lt_of_le (hγ_dist s hs) (min_le_right _ _)) v
            exact mul_le_mul_of_nonneg_left hsp ht_pos.le
          have hmono : ∫ s in (0 : ℝ)..1, riemSpeed g (γ s) (deriv γ s) ≤
              ∫ _s in (0 : ℝ)..1, t * ((1 + ε) * riemSpeed g x v) := by
            by_cases hint : IntervalIntegrable (fun s => riemSpeed g (γ s) (deriv γ s)) volume 0 1
            · exact intervalIntegral.integral_mono_on zero_le_one hint
                intervalIntegrable_const hpt_s
            · rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_const, sub_zero,
                smul_eq_mul, one_mul]
              exact mul_nonneg ht_pos.le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
          simpa using hmono
        have htot : |mcshaneExt Ω B g (fun p => p i) (x + t • v - y) -
            mcshaneExt Ω B g (fun p => p i) (x - y)| ≤ t * ((1 + ε) * riemSpeed g x v) :=
          hlip.trans (hdist.trans hlen)
        rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
        have hmul := mul_le_mul_of_nonneg_left htot (inv_pos.mpr ht_pos).le
        rwa [inv_mul_cancel_left₀ ht_pos.ne'] at hmul
    have hint_diff : Integrable
        (fun y : R3 => polyMollifier3D h y * (t⁻¹ * (f (x + t • v - y) - f (x - y)))) volume := by
      have heq : (fun y : R3 => polyMollifier3D h y * (t⁻¹ * (f (x + t • v - y) - f (x - y)))) =
          fun y => t⁻¹ * (polyMollifier3D h y * f (x + t • v - y) -
            polyMollifier3D h y * f (x - y)) := by
        ext y; ring
      rw [heq]
      exact ((hint_shift (x + t • v)).sub (hint_shift x)).const_mul t⁻¹
    calc |∫ y : R3, polyMollifier3D h y * (t⁻¹ * (f (x + t • v - y) - f (x - y)))|
        = ‖∫ y : R3, polyMollifier3D h y * (t⁻¹ * (f (x + t • v - y) - f (x - y)))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ y : R3, ‖polyMollifier3D h y * (t⁻¹ * (f (x + t • v - y) - f (x - y)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : R3, polyMollifier3D h y * ((1 + ε) * riemSpeed g x v) :=
          integral_mono hint_diff.norm (hphi_int.mul_const _) hpt
      _ = (1 + ε) * riemSpeed g x v := by
          rw [integral_mul_const, integral_polyMollifier3D_eq_one hh_pos, one_mul]
  -- Step 2: take `t → 0⁺` via `HasDerivAt` of `t ↦ mollify3D h f (x + t • v)`.
  have hline : HasDerivAt (fun t : ℝ => mollify3D h f (x + t • v))
      (fderiv ℝ (mollify3D h f) x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt (mollify3D h f) (fderiv ℝ (mollify3D h f) x) (x + (0 : ℝ) • v) := by
      simpa using (hf_c2.differentiable (by norm_num) x).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 h1
  have htend : Tendsto (fun t : ℝ => |t⁻¹ * (mollify3D h f (x + t • v) - mollify3D h f x)|)
      (𝓝[>] (0 : ℝ)) (𝓝 |fderiv ℝ (mollify3D h f) x v|) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
      (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
    exact ((continuous_abs.tendsto _).comp h0).congr fun t => by simp [smul_eq_mul]
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht
  exact hdiff_le t ht.1 ht.2

/-- Quadratic-form gradient bound `‖∇(Φ_{h,i})(x)‖²_{g(x)⁻¹} ≤ (1 + ε)²` from
`mollifiedMcShaneMap_dirDeriv_bound`. -/
theorem gradVec_quadForm_inv_le_sq_of_dirDeriv_bound {g : AnisoMatR 3} {u : R3 → ℝ} {x : R3}
    {C : ℝ} (_hC : 0 ≤ C) (hGx : (g x).PosDef)
    (hdir : ∀ v : R3, |fderiv ℝ u x v| ≤ C * riemSpeed g x v) :
    dotProduct (gradVec u x) ((g x)⁻¹.mulVec (gradVec u x)) ≤ C ^ 2 := by
  let w : Fin 3 → ℝ := gradVec u x
  let v : R3 := WithLp.toLp 2 ((g x)⁻¹.mulVec w)
  have hfv : fderiv ℝ u x v = dotProduct w v.ofLp := by
    have hv_dec : v = ∑ j : Fin 3, (v j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_dec, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, w, gradVec]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hQ_eq : dotProduct v.ofLp ((g x).mulVec v.ofLp) = dotProduct w ((g x)⁻¹.mulVec w) := by
    have hv_of : v.ofLp = (g x)⁻¹.mulVec w := rfl
    have hGu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hGx.det_pos.ne'
    rw [hv_of, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (g x) hGu, Matrix.one_mulVec,
      dotProduct_comm]
  have hQ_nn : 0 ≤ dotProduct w ((g x)⁻¹.mulVec w) := by
    have := hGx.inv.posSemidef.dotProduct_mulVec_nonneg w
    simpa [star_trivial] using this
  have hbound := hdir v
  rw [hfv, show dotProduct w v.ofLp = dotProduct w ((g x)⁻¹.mulVec w) from rfl,
    abs_of_nonneg hQ_nn] at hbound
  unfold riemSpeed at hbound
  rw [hQ_eq] at hbound
  have hsq : (dotProduct w ((g x)⁻¹.mulVec w)) ^ 2 ≤
      C ^ 2 * dotProduct w ((g x)⁻¹.mulVec w) := by
    calc (dotProduct w ((g x)⁻¹.mulVec w)) ^ 2
        ≤ (C * Real.sqrt (dotProduct w ((g x)⁻¹.mulVec w))) ^ 2 :=
          pow_le_pow_left₀ hQ_nn hbound 2
      _ = C ^ 2 * (Real.sqrt (dotProduct w ((g x)⁻¹.mulVec w))) ^ 2 := mul_pow _ _ 2
      _ = C ^ 2 * dotProduct w ((g x)⁻¹.mulVec w) := by rw [Real.sq_sqrt hQ_nn]
  nlinarith

/-- Pointwise mollification error `|Φ_{h,i}(x) - φ₀_i(x)| ≤ C_g √3 h` on `closedBox3 L`. -/
theorem abs_mollifiedMcShaneMap_sub_mcshane_le {L δ_Ω C_g h : ℝ}
    (hL : 0 < L) (hδ : 0 < δ_Ω) (hCg : 0 < C_g)
    (hh_pos : 0 < h) (hh_δ : Real.sqrt 3 * h < 2 * δ_Ω)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hK_sub : closedBox3 (L + 4 * δ_Ω) ⊆ Ω)
    (hB_sub : B ⊆ Ω) (hB_ne : B.Nonempty)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hdist_le : ∀ a ∈ closedBox3 (L + 4 * δ_Ω), ∀ b ∈ closedBox3 (L + 4 * δ_Ω),
      riemDist Ω g a b ≤ C_g * ‖a - b‖)
    {x : R3} (hx : x ∈ closedBox3 L) (i : Fin 3) :
    |mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h x i - mcshaneExt Ω B g (fun p => p i) x| ≤
      C_g * (Real.sqrt 3 * h) := by
  set M := L + 4 * δ_Ω
  have hM : 0 < M := by dsimp only [M]; linarith
  set f := mcshaneTruncCoord Ω B g M i
  set φ₀ := mcshaneExt Ω B g (fun p => p i)
  obtain ⟨hf_meas, C_bd, hC_nn, hf_bd⟩ := mcshaneTruncCoord_meas_and_bdd hM hCg hg_cont hK_sub
    hB_sub hB_ne hconn hdom hdist_le i
  have hcoord_lip : ∀ p ∈ B, ∀ q ∈ B, q i - p i ≤ riemDist Ω g q p := fun p hp q hq => by
    calc q i - p i ≤ |q i - p i| := le_abs_self _
      _ = ‖(q - p) i‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖q - p‖ := PiLp.norm_apply_le (q - p) i
      _ ≤ riemDist Ω g q p := hdom q hq p hp
  have hphi_int : Integrable (polyMollifier3D h) volume := integrable_polyMollifier3D hh_pos
  have hint_shift : Integrable (fun y : R3 => polyMollifier3D h y * f (x - y)) volume := by
    refine (hphi_int.const_mul C_bd).mono'
      (hphi_int.aestronglyMeasurable.mul (hf_meas.comp_quasiMeasurePreserving
        ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving))
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos y)]
    linarith [mul_le_mul_of_nonneg_left (hf_bd (x - y)) (polyMollifier3D_nonneg hh_pos y)]
  have hsub : mollifiedMcShaneMap Ω B g M h x i - φ₀ x =
      ∫ y : R3, polyMollifier3D h y * (f (x - y) - φ₀ x) := by
    change mollify3D h f x - φ₀ x = _
    unfold mollify3D
    have hc : φ₀ x = ∫ y : R3, polyMollifier3D h y * φ₀ x := by
      rw [integral_mul_const, integral_polyMollifier3D_eq_one hh_pos, one_mul]
    conv_lhs => rw [hc]
    rw [← integral_sub hint_shift (hphi_int.mul_const (φ₀ x))]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [hsub]
  have hpt : ∀ y : R3,
      ‖polyMollifier3D h y * (f (x - y) - φ₀ x)‖ ≤
        polyMollifier3D h y * (C_g * (Real.sqrt 3 * h)) := by
    intro y
    by_cases hy : Real.sqrt 3 * h < ‖y‖
    · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hy, zero_mul, norm_zero, zero_mul]
    · push Not at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos y)]
      refine mul_le_mul_of_nonneg_left ?_ (polyMollifier3D_nonneg hh_pos y)
      have hxy_K : x - y ∈ closedBox3 M := fun j => by
        have hyj : |y j| ≤ Real.sqrt 3 * h := by
          calc |y j| = ‖y j‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖y‖ := PiLp.norm_apply_le y j
            _ ≤ Real.sqrt 3 * h := hy
        have hxj := hx j
        have habs := abs_le.mp hyj
        dsimp only [M]
        exact ⟨by change -M / 2 ≤ x j - y j; linarith,
          by change x j - y j ≤ M / 2; linarith⟩
      have hx_K : x ∈ closedBox3 M := closedBox3_mono (by linarith) hx
      have hfeq : f (x - y) = φ₀ (x - y) := Set.indicator_of_mem hxy_K _
      rw [hfeq]
      have hlip := mcshaneExt_lipschitz hg_cont hB_sub hB_ne hconn hcoord_lip
        (hK_sub hxy_K) (hK_sub hx_K)
      have hd := hdist_le (x - y) hxy_K x hx_K
      have hnorm : ‖(x - y) - x‖ = ‖y‖ := by
        rw [show (x - y) - x = -y by abel, norm_neg]
      rw [hnorm] at hd
      calc |φ₀ (x - y) - φ₀ x| ≤ riemDist Ω g (x - y) x := hlip
        _ ≤ C_g * ‖y‖ := hd
        _ ≤ C_g * (Real.sqrt 3 * h) := mul_le_mul_of_nonneg_left hy hCg.le
  have hint_sub : Integrable (fun y : R3 => polyMollifier3D h y * (f (x - y) - φ₀ x)) volume := by
    have heq : (fun y : R3 => polyMollifier3D h y * (f (x - y) - φ₀ x)) =
        fun y => polyMollifier3D h y * f (x - y) - polyMollifier3D h y * φ₀ x := by
      ext y; ring
    rw [heq]
    exact hint_shift.sub (hphi_int.mul_const (φ₀ x))
  calc |∫ y : R3, polyMollifier3D h y * (f (x - y) - φ₀ x)|
      = ‖∫ y : R3, polyMollifier3D h y * (f (x - y) - φ₀ x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y : R3, ‖polyMollifier3D h y * (f (x - y) - φ₀ x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : R3, polyMollifier3D h y * (C_g * (Real.sqrt 3 * h)) :=
        integral_mono hint_sub.norm (hphi_int.mul_const _) hpt
    _ = C_g * (Real.sqrt 3 * h) := by
        rw [integral_mul_const, integral_polyMollifier3D_eq_one hh_pos, one_mul]

/-- Collar distance bound: whenever `x ∈ closedBox3 L` is within Euclidean distance `r` of some
boundary point `p ∈ B ∩ closedBox3 L` and `0 < h ≤ r`, `|Φ_{h,i}(x) - x_i| ≤ (C_g(√3+1) + 1) r`. -/
theorem abs_mollifiedMcShaneMap_sub_id_le {L δ_Ω C_g h r : ℝ}
    (hL : 0 < L) (hδ : 0 < δ_Ω) (hCg : 0 < C_g)
    (hh_pos : 0 < h) (hh_le_r : h ≤ r) (hh_δ : Real.sqrt 3 * h < 2 * δ_Ω)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hK_sub : closedBox3 (L + 4 * δ_Ω) ⊆ Ω)
    (hB_sub : B ⊆ Ω) (hB_ne : B.Nonempty)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hdist_le : ∀ a ∈ closedBox3 (L + 4 * δ_Ω), ∀ b ∈ closedBox3 (L + 4 * δ_Ω),
      riemDist Ω g a b ≤ C_g * ‖a - b‖)
    {x p : R3} (hx : x ∈ closedBox3 L) (hp_B : p ∈ B) (hp_box : p ∈ closedBox3 L)
    (hxp : ‖x - p‖ ≤ r) (i : Fin 3) :
    |mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h x i - x i| ≤
      (C_g * (Real.sqrt 3 + 1) + 1) * r := by
  have hcoord_lip : ∀ a ∈ B, ∀ b ∈ B, b i - a i ≤ riemDist Ω g b a := fun a ha b hb => by
    calc b i - a i ≤ |b i - a i| := le_abs_self _
      _ = ‖(b - a) i‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖b - a‖ := PiLp.norm_apply_le (b - a) i
      _ ≤ riemDist Ω g b a := hdom b hb a ha
  have h1 := abs_mollifiedMcShaneMap_sub_mcshane_le hL hδ hCg hh_pos hh_δ hg_cont hK_sub hB_sub
    hB_ne hconn hdom hdist_le hx i
  have hφp : mcshaneExt Ω B g (fun q => q i) p = p i :=
    mcshaneExt_eq_on_bdry hB_sub hcoord_lip hp_B
  have hx_K : x ∈ closedBox3 (L + 4 * δ_Ω) := closedBox3_mono (by linarith) hx
  have hp_K : p ∈ closedBox3 (L + 4 * δ_Ω) := closedBox3_mono (by linarith) hp_box
  have h2 : |mcshaneExt Ω B g (fun q => q i) x - p i| ≤ C_g * r := by
    rw [← hφp]
    exact (mcshaneExt_lipschitz hg_cont hB_sub hB_ne hconn hcoord_lip (hK_sub hx_K)
      (hK_sub hp_K)).trans ((hdist_le x hx_K p hp_K).trans (mul_le_mul_of_nonneg_left hxp hCg.le))
  have h3 : |p i - x i| ≤ r := by
    calc |p i - x i| = |x i - p i| := abs_sub_comm _ _
      _ = ‖(x - p) i‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) i
      _ ≤ r := hxp
  have htri : |mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h x i - x i| ≤
      |mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h x i - mcshaneExt Ω B g (fun q => q i) x| +
      |mcshaneExt Ω B g (fun q => q i) x - p i| + |p i - x i| := by
    have hsplit : mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h x i - x i =
        (mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h x i - mcshaneExt Ω B g (fun q => q i) x) +
        (mcshaneExt Ω B g (fun q => q i) x - p i) + (p i - x i) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hhr : C_g * (Real.sqrt 3 * h) ≤ C_g * (Real.sqrt 3 * r) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_le_r (Real.sqrt_nonneg 3)) hCg.le
  linarith

end MollifiedMcShane3D

/-! ## Section 3: Collar Blending & Unconditional Filling-Volume Minimality (Zero `hΦ_c2`) -/

section CollarBlendingAndMinimality

/-- Smooth collar-blended map `Ψ_{h, r}(x) = x + χ_r(x) • (Φ_h(x) - x)`:
`ContDiff ℝ 2`, fixes all 6 faces of `∂Q_L`, agrees with `Φ_h` on `closedBox3 (L - 2 r)`, and
has collar Jacobian determinant bounded uniformly independently of `h` and `r`. -/
noncomputable def collarBlendMap (L r : ℝ) (Φ : R3 → R3) (x : R3) : R3 :=
  x + collarChi L r x • (Φ x - x)

theorem contDiff_collarBlendMap {L r : ℝ} {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 2 (collarBlendMap L r Φ) := by
  unfold collarBlendMap
  exact contDiff_id.add ((contDiff_collarChi L r).smul (hΦ.sub contDiff_id))

theorem collarBlendMap_eq_id_on_faces {L r : ℝ} (hr : 0 < r) (Φ : R3 → R3) :
    ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      collarBlendMap L r Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
      collarBlendMap L r Φ (boxPoint stdBasis3 j (-L / 2) y) =
        boxPoint stdBasis3 j (-L / 2) y := by
  intro j y _
  have hcoord : ∀ s : ℝ, (boxPoint stdBasis3 j s y) j = s := fun s => by
    have h := boxPoint_inner_same stdBasis3 j s y
    rwa [inner_stdBasis3_eq] at h
  constructor
  · unfold collarBlendMap
    rw [collarChi_eq_zero_of_face hr j (Or.inr (le_of_eq (hcoord (L / 2)).symm)),
      zero_smul, add_zero]
  · unfold collarBlendMap
    rw [collarChi_eq_zero_of_face hr j (Or.inl (le_of_eq (hcoord (-L / 2)))),
      zero_smul, add_zero]

/-- On `closedBox3 (L - 2 r)` (with `0 < r < L / 4`), `fderiv ℝ (collarBlendMap L r Φ) x =
fderiv ℝ Φ x` pointwise everywhere. -/
theorem fderiv_collarBlendMap_eq_on_inner {L r : ℝ} (_hL : 0 < L) (hr_pos : 0 < r)
    (hr_lt : r < L / 4) {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ) {x : R3}
    (hx : x ∈ closedBox3 (L - 2 * r)) :
    fderiv ℝ (collarBlendMap L r Φ) x = fderiv ℝ Φ x := by
  have hLr : 0 < L - 2 * r := by linarith
  -- Step 1: exact equality on the open inner cube `(-L/2 + r, L/2 - r)³`.
  let U : Set R3 := {z : R3 | ∀ m : Fin 3, -(L - 2 * r) / 2 < z m ∧ z m < (L - 2 * r) / 2}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ m : Fin 3, (fun z : R3 => z m) ⁻¹' Set.Ioo (-(L - 2 * r) / 2)
        ((L - 2 * r) / 2) := by
      ext z; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun m =>
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) m).continuous
  have hopen : ∀ z ∈ U, fderiv ℝ (collarBlendMap L r Φ) z = fderiv ℝ Φ z := fun z hz => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU_open.mem_nhds hz] with w hw
    have hw_cl : w ∈ closedBox3 (L - 2 * r) := fun m => ⟨(hw m).1.le, (hw m).2.le⟩
    unfold collarBlendMap
    rw [collarChi_eq_one_on_inner hr_pos hw_cl, one_smul]
    abel
  -- Step 2: radial shrinking `seq n = (1 - 1 / (n + 2)) • x ∈ U` + continuity of `fderiv`.
  let seq : ℕ → R3 := fun n => (1 - 1 / ((n : ℝ) + 2)) • x
  have hseq_U : ∀ n : ℕ, seq n ∈ U := fun n m => by
    have hxm := hx m
    have hc_pos : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    change -(L - 2 * r) / 2 < (1 - 1 / ((n : ℝ) + 2)) * x m ∧
      (1 - 1 / ((n : ℝ) + 2)) * x m < (L - 2 * r) / 2
    constructor <;> nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h0' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        h0.congr fun n => by push_cast; ring_nf
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0'
    simpa only [one_smul] using h1.smul_const x
  have hc1 : Continuous (fderiv ℝ (collarBlendMap L r Φ)) :=
    (contDiff_collarBlendMap hΦ).continuous_fderiv (by norm_num)
  have hc2 : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
  have ht1 := hc1.continuousAt.tendsto.comp hseq_tendsto
  have ht2 := hc2.continuousAt.tendsto.comp hseq_tendsto
  have ht1' : Tendsto (fun n => fderiv ℝ Φ (seq n)) atTop
      (𝓝 (fderiv ℝ (collarBlendMap L r Φ) x)) :=
    ht1.congr fun n => hopen (seq n) (hseq_U n)
  exact tendsto_nhds_unique ht1' ht2

/-- Every point `x ∈ boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 r)` lies within Euclidean
distance `r` of a boundary point `p ∈ B ∩ closedBox3 L`. -/
private theorem exists_bdry_near_collar_point {L r : ℝ} {B : Set R3}
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    {x : R3} (hx_in : x ∈ boxSetND stdBasis3 L)
    (hx_out : x ∉ boxSetND stdBasis3 (L - 2 * r)) :
    ∃ p ∈ B, p ∈ closedBox3 L ∧ ‖x - p‖ ≤ r := by
  have hx_coord : ∀ m : Fin 3, -L / 2 < x m ∧ x m ≤ L / 2 := fun m => by
    have hm := hx_in m
    rwa [inner_stdBasis3_eq] at hm
  have hex : ∃ j : Fin 3, x j ≤ -(L - 2 * r) / 2 ∨ (L - 2 * r) / 2 < x j := by
    by_contra hall
    push Not at hall
    apply hx_out
    intro m
    rw [inner_stdBasis3_eq]
    exact hall m
  obtain ⟨j, hj⟩ := hex
  let y : Fin 2 → ℝ := fun k => x (j.succAbove k)
  have hy : y ∈ boxCube 2 L := fun k _ => hx_coord (j.succAbove k)
  have hbp_same : ∀ s : ℝ, (boxPoint stdBasis3 j s y) j = s := fun s => by
    have h := boxPoint_inner_same stdBasis3 j s y
    rwa [inner_stdBasis3_eq] at h
  have hbp_other : ∀ (s : ℝ) (k : Fin 2),
      (boxPoint stdBasis3 j s y) (j.succAbove k) = x (j.succAbove k) := fun s k => by
    have h := boxPoint_inner_succAbove stdBasis3 j s y k
    rwa [inner_stdBasis3_eq] at h
  have hnorm_bp : ∀ s : ℝ, ‖x - boxPoint stdBasis3 j s y‖ = |x j - s| := fun s => by
    have hsq : ‖x - boxPoint stdBasis3 j s y‖ ^ 2 = (x j - s) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ m : Fin 3, ‖(x - boxPoint stdBasis3 j s y) m‖ ^ 2 =
          if m = j then (x j - s) ^ 2 else 0 := fun m => by
        refine Fin.succAboveCases j ?_ ?_ m
        · simp [hbp_same s, Real.norm_eq_abs, sq_abs]
        · intro k
          simp [Fin.succAbove_ne j k, hbp_other s k]
      simp_rw [hterm]
      simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  have hbp_cl : ∀ s : ℝ, -L / 2 ≤ s → s ≤ L / 2 → boxPoint stdBasis3 j s y ∈ closedBox3 L :=
    fun s hlo hhi m => by
      refine Fin.succAboveCases j ?_ ?_ m
      · rw [hbp_same s]; exact ⟨hlo, hhi⟩
      · intro k; rw [hbp_other s k]; exact ⟨(hx_coord _).1.le, (hx_coord _).2⟩
  rcases hj with hlo | hhi
  · refine ⟨boxPoint stdBasis3 j (-L / 2) y, (hfaces_B j y hy).2,
      hbp_cl (-L / 2) le_rfl (by linarith [(hx_coord j).1, (hx_coord j).2]), ?_⟩
    rw [hnorm_bp (-L / 2), abs_of_nonneg (by linarith [(hx_coord j).1])]
    linarith
  · refine ⟨boxPoint stdBasis3 j (L / 2) y, (hfaces_B j y hy).1,
      hbp_cl (L / 2) (by linarith [(hx_coord j).1, (hx_coord j).2]) le_rfl, ?_⟩
    rw [hnorm_bp (L / 2), abs_of_nonpos (by linarith [(hx_coord j).2])]
    linarith

/-- Entrywise & determinant collar bound: if `|Φ x i - x i| ≤ D_0 * r` and `|∂_j Φ_i(x)| ≤ D_1`
at `x`, then `|det(D(collarBlendMap L r Φ)(x))| ≤ 6 * (4 * D_0 + D_1 + 2) ^ 3`, **independent of
`r`**! -/
theorem abs_det_fderiv_collarBlendMap_le {L r D_0 D_1 : ℝ} (hr : 0 < r)
    (hD0 : 0 ≤ D_0) (hD1 : 0 ≤ D_1) {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ) {x : R3}
    (hdist : ∀ i : Fin 3, |Φ x i - x i| ≤ D_0 * r)
    (hgrad : ∀ i j : Fin 3,
      |fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1)| ≤ D_1) :
    |(clmToMat (fderiv ℝ (collarBlendMap L r Φ) x)).det| ≤
      6 * (4 * D_0 + D_1 + 2) ^ 3 := by
  let M_e : ℝ := 4 * D_0 + D_1 + 2
  have hMe_nn : 0 ≤ M_e := by dsimp only [M_e]; linarith
  have hentry : ∀ i j : Fin 3,
      |clmToMat (fderiv ℝ (collarBlendMap L r Φ) x) i j| ≤ M_e := by
    intro i j
    -- Compute `∂_j (Ψ_i)(x) = δ_{ij} + (∂_j χ)(Φ_i - x_i) + χ (∂_j Φ_i - δ_{ij})`.
    have hΨ_c2 : ContDiff ℝ 2 (collarBlendMap L r Φ) := contDiff_collarBlendMap hΦ
    have hcomp_i : fderiv ℝ (fun z => collarBlendMap L r Φ z i) x =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (collarBlendMap L r Φ) x) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hΨ_c2.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have hval : clmToMat (fderiv ℝ (collarBlendMap L r Φ) x) i j =
        fderiv ℝ (fun z => collarBlendMap L r Φ z i) x (EuclideanSpace.single j 1) := by
      unfold clmToMat; rw [hcomp_i]; rfl
    rw [hval]
    have hfun : (fun z : R3 => collarBlendMap L r Φ z i) =
        (fun z => z i) + collarChi L r * ((fun z => Φ z i) - fun z => z i) := rfl
    have hd_id : HasFDerivAt (fun z : R3 => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hd_chi : HasFDerivAt (collarChi L r) (fderiv ℝ (collarChi L r) x) x :=
      ((contDiff_collarChi L r).differentiable (by norm_num) x).hasFDerivAt
    have hd_Phi : HasFDerivAt (fun z : R3 => Φ z i) (fderiv ℝ (fun z => Φ z i) x) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hΦ).differentiable (by norm_num) x
        |>.hasFDerivAt)
    have hd_tot := hd_id.add (hd_chi.mul (hd_Phi.sub hd_id))
    rw [hfun, hd_tot.fderiv]
    simp only [add_apply, smul_apply, sub_apply, Pi.sub_apply, smul_eq_mul]
    have hproj_abs : |(EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ))| ≤ 1 := by
      change |(EuclideanSpace.single j (1 : ℝ)) i| ≤ 1
      by_cases hij : i = j <;> simp [hij]
    have hchi_b := collarChi_bounds L r x
    have hdchi_le := abs_fderiv_collarChi_basis_le (L := L) hr x j
    have hprod1 : |fderiv ℝ (collarChi L r) x (EuclideanSpace.single j 1) * (Φ x i - x i)| ≤
        4 * D_0 := by
      rw [abs_mul]
      calc |fderiv ℝ (collarChi L r) x (EuclideanSpace.single j 1)| * |Φ x i - x i|
          ≤ (4 / r) * (D_0 * r) :=
            mul_le_mul hdchi_le (hdist i) (abs_nonneg _) (by positivity)
        _ = 4 * D_0 := by field_simp [hr.ne']
    have hprod2 : |collarChi L r x * (fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1) -
        (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ)))| ≤ D_1 + 1 := by
      rw [abs_mul, abs_of_nonneg hchi_b.1]
      have hsub_le : |fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1) -
          (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ))| ≤ D_1 + 1 := by
        calc |fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1) -
              (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ))|
            ≤ |fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1)| +
              |(EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ))| :=
              abs_sub _ _
          _ ≤ D_1 + 1 := add_le_add (hgrad i j) hproj_abs
      calc collarChi L r x * |fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1) -
              (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ))|
          ≤ 1 * (D_1 + 1) := mul_le_mul hchi_b.2 hsub_le (abs_nonneg _) zero_le_one
        _ = D_1 + 1 := one_mul _
    have htri := abs_add_le
      ((EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ)))
      (collarChi L r x * (fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1) -
        (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ))) +
        fderiv ℝ (collarChi L r) x (EuclideanSpace.single j 1) * (Φ x i - x i))
    have htri2 := abs_add_le
      (collarChi L r x * (fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1) -
        (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single j (1 : ℝ))))
      (fderiv ℝ (collarChi L r) x (EuclideanSpace.single j 1) * (Φ x i - x i))
    have hcomm :
        (Φ x i - x i) * fderiv ℝ (collarChi L r) x (EuclideanSpace.single j 1) =
        fderiv ℝ (collarChi L r) x (EuclideanSpace.single j 1) * (Φ x i - x i) := mul_comm _ _
    rw [hcomm]
    dsimp only [M_e]
    linarith
  set J := clmToMat (fderiv ℝ (collarBlendMap L r Φ) x)
  rw [Matrix.det_fin_three]
  have htriple : ∀ a b c : ℝ, |a| ≤ M_e → |b| ≤ M_e → |c| ≤ M_e → |a * b * c| ≤ M_e ^ 3 :=
    fun a b c ha hb hc => by
      rw [abs_mul, abs_mul]
      have hab : |a| * |b| ≤ M_e * M_e := mul_le_mul ha hb (abs_nonneg b) hMe_nn
      calc |a| * |b| * |c| ≤ (M_e * M_e) * M_e := mul_le_mul hab hc (abs_nonneg c) (by positivity)
        _ = M_e ^ 3 := by ring
  have h1 := htriple (J 0 0) (J 1 1) (J 2 2) (hentry 0 0) (hentry 1 1) (hentry 2 2)
  have h2 := htriple (J 0 0) (J 1 2) (J 2 1) (hentry 0 0) (hentry 1 2) (hentry 2 1)
  have h3 := htriple (J 0 1) (J 1 0) (J 2 2) (hentry 0 1) (hentry 1 0) (hentry 2 2)
  have h4 := htriple (J 0 1) (J 1 2) (J 2 0) (hentry 0 1) (hentry 1 2) (hentry 2 0)
  have h5 := htriple (J 0 2) (J 1 0) (J 2 1) (hentry 0 2) (hentry 1 0) (hentry 2 1)
  have h6 := htriple (J 0 2) (J 1 1) (J 2 0) (hentry 0 2) (hentry 1 1) (hentry 2 0)
  have hs1 := abs_sub
    (J 0 0 * J 1 1 * J 2 2 - J 0 0 * J 1 2 * J 2 1 - J 0 1 * J 1 0 * J 2 2 +
      J 0 1 * J 1 2 * J 2 0 + J 0 2 * J 1 0 * J 2 1)
    (J 0 2 * J 1 1 * J 2 0)
  have hs2 := abs_add_le
    (J 0 0 * J 1 1 * J 2 2 - J 0 0 * J 1 2 * J 2 1 - J 0 1 * J 1 0 * J 2 2 +
      J 0 1 * J 1 2 * J 2 0)
    (J 0 2 * J 1 0 * J 2 1)
  have hs3 := abs_add_le
    (J 0 0 * J 1 1 * J 2 2 - J 0 0 * J 1 2 * J 2 1 - J 0 1 * J 1 0 * J 2 2)
    (J 0 1 * J 1 2 * J 2 0)
  have hs4 := abs_sub
    (J 0 0 * J 1 1 * J 2 2 - J 0 0 * J 1 2 * J 2 1)
    (J 0 1 * J 1 0 * J 2 2)
  have hs5 := abs_sub (J 0 0 * J 1 1 * J 2 2) (J 0 0 * J 1 2 * J 2 1)
  dsimp only [M_e] at h1 h2 h3 h4 h5 h6
  linarith

private theorem integrableOn_boxSetND_real_ah66 (a : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND stdBasis3 a) volume := by
  have hC := integrableOn_boxSetND_of_continuous stdBasis3 a (Complex.continuous_ofReal.comp hf)
  exact (Complex.reCLM.integrable_comp hC).congr (Eventually.of_forall fun _ => by simp)

private theorem continuous_clmToMat_fderiv_ah66 {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ) :
    Continuous (fun x => clmToMat (fderiv ℝ Φ x)) := by
  refine continuous_matrix fun i j => ?_
  have h1 : Continuous (fun x => fderiv ℝ Φ x (EuclideanSpace.single j 1)) :=
    (ContinuousLinearMap.apply ℝ R3 (EuclideanSpace.single j 1)).continuous.comp
      (hΦ.continuous_fderiv (by norm_num))
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h1

/-- Core master collar inequality: for any `ε ∈ (0, 1]`, `r ∈ (0, L/4)`, and sufficiently small
`h ∈ (0, r]`, the collar-blended mollified McShane map satisfies both the inner-cube Jacobian
lower bound and the inner-cube `(1 + ε)`-`g`-Lipschitz bound. -/
private theorem collar_blend_master_estimate {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : closedBox3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) :
    ∃ (δ_Ω C_g M_col : ℝ), 0 < δ_Ω ∧ 0 < C_g ∧ 0 ≤ M_col ∧
      closedBox3 (L + 4 * δ_Ω) ⊆ Ω ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ h₀ : ℝ, 0 < h₀ ∧
          ∀ (r h : ℝ), 0 < r → r < L / 4 → 0 < h → h ≤ r → h ≤ h₀ →
            let Φ := mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h
            ContDiff ℝ 2 Φ ∧
            (∀ x ∈ closedBox3 L, ∀ i : Fin 3,
              dotProduct (gradVec (fun y => Φ y i) x)
                ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ (1 + ε) ^ 2) ∧
            (∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ 3 * C_g * h) ∧
            L ^ 3 - M_col * (6 * L ^ 2 * r) ≤
              ∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Φ x)).det) := by
  obtain ⟨δ_Ω, hδ_pos, hK_sub⟩ := exists_thickening_closedBox3 hL hQ_sub_int
  set M := L + 4 * δ_Ω
  have hM : 0 < M := by dsimp only [M]; linarith
  obtain ⟨C_g, c_g, hCg_pos, _, hspd_upper, _, hdist_le, hmod⟩ :=
    exists_metric_bounds_closedBox3 hM hg_cont hg_pd hK_sub
  have hB_ne : B.Nonempty :=
    ⟨boxPoint stdBasis3 0 (L / 2) (fun _ => 0),
      (hfaces_B 0 (fun _ => 0) fun _ _ => ⟨by linarith, by linarith⟩).1⟩
  let D_0 : ℝ := C_g * (Real.sqrt 3 + 1) + 1
  let D_1 : ℝ := 2 * C_g
  let M_col : ℝ := 6 * (4 * D_0 + D_1 + 2) ^ 3
  have hD0_nn : 0 ≤ D_0 := by dsimp only [D_0]; positivity
  have hD1_nn : 0 ≤ D_1 := by dsimp only [D_1]; positivity
  have hMcol_nn : 0 ≤ M_col := by dsimp only [M_col]; positivity
  refine ⟨δ_Ω, C_g, M_col, hδ_pos, hCg_pos, hMcol_nn, hK_sub, ?_⟩
  intro ε hε_pos hε_le
  obtain ⟨ρ, hρ_pos, hρ_mod⟩ := hmod ε hε_pos
  let h₀ : ℝ := min (δ_Ω / (2 * Real.sqrt 3)) (ρ / (4 * Real.sqrt 3))
  have hh₀_pos : 0 < h₀ := lt_min (by positivity) (by positivity)
  refine ⟨h₀, hh₀_pos, fun r h hr_pos hr_lt hh_pos hh_le_r hh_le_h₀ => ?_⟩
  intro Φ
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hh_δ : Real.sqrt 3 * h < δ_Ω := by
    have h1 : h ≤ δ_Ω / (2 * Real.sqrt 3) := hh_le_h₀.trans (min_le_left _ _)
    calc Real.sqrt 3 * h ≤ Real.sqrt 3 * (δ_Ω / (2 * Real.sqrt 3)) :=
          mul_le_mul_of_nonneg_left h1 hsqrt3_pos.le
      _ = δ_Ω / 2 := by field_simp [hsqrt3_pos.ne']
      _ < δ_Ω := by linarith
  have hh_ρ : Real.sqrt 3 * h < ρ / 2 := by
    have h1 : h ≤ ρ / (4 * Real.sqrt 3) := hh_le_h₀.trans (min_le_right _ _)
    calc Real.sqrt 3 * h ≤ Real.sqrt 3 * (ρ / (4 * Real.sqrt 3)) :=
          mul_le_mul_of_nonneg_left h1 hsqrt3_pos.le
      _ = ρ / 4 := by field_simp [hsqrt3_pos.ne']
      _ < ρ / 2 := by linarith
  have hΦ_c2 : ContDiff ℝ 2 Φ :=
    contDiff_mollifiedMcShaneMap hM hCg_pos hh_pos hg_cont hK_sub hB_sub hB_ne hconn hdom hdist_le
  have hdir : ∀ x ∈ closedBox3 L, ∀ i : Fin 3, ∀ v : R3,
      |fderiv ℝ (fun y => Φ y i) x v| ≤ (1 + ε) * riemSpeed g x v := fun x hx i v =>
    mollifiedMcShaneMap_dirDeriv_bound hL hδ_pos hCg_pos hε_pos hρ_pos hh_pos hh_δ hh_ρ
      hg_cont hK_sub hB_sub hB_ne hconn hdom hdist_le hρ_mod hx i v
  have hgrad_quad : ∀ x ∈ closedBox3 L, ∀ i : Fin 3,
      dotProduct (gradVec (fun y => Φ y i) x)
        ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ (1 + ε) ^ 2 := fun x hx i =>
    gradVec_quadForm_inv_le_sq_of_dirDeriv_bound (by linarith) (hg_pd x) (hdir x hx i)
  have hbdry_err : ∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ 3 * C_g * h := fun p ⟨hp_B, hp_cl⟩ => by
    have hcoord_lip : ∀ (i : Fin 3), ∀ a ∈ B, ∀ b ∈ B, b i - a i ≤ riemDist Ω g b a :=
      fun i a ha b hb => by
        calc b i - a i ≤ |b i - a i| := le_abs_self _
          _ = ‖(b - a) i‖ := by rw [Real.norm_eq_abs]; rfl
          _ ≤ ‖b - a‖ := PiLp.norm_apply_le (b - a) i
          _ ≤ riemDist Ω g b a := hdom b hb a ha
    have hci : ∀ i : Fin 3, |Φ p i - p i| ≤ C_g * (Real.sqrt 3 * h) := fun i => by
      have hφp : mcshaneExt Ω B g (fun q => q i) p = p i :=
        mcshaneExt_eq_on_bdry hB_sub (hcoord_lip i) hp_B
      rw [← hφp]
      exact abs_mollifiedMcShaneMap_sub_mcshane_le hL hδ_pos hCg_pos hh_pos (by linarith)
        hg_cont hK_sub hB_sub hB_ne hconn hdom hdist_le hp_cl i
    have hsq : ‖Φ p - p‖ ^ 2 ≤ (3 * C_g * h) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin 3, ‖(Φ p - p) i‖ ^ 2 ≤
          ∑ _i : Fin 3, (C_g * (Real.sqrt 3 * h)) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hci i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum
      have h3 : (3 : ℝ) * (C_g * (Real.sqrt 3 * h)) ^ 2 = (3 * C_g * h) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith
    nlinarith [norm_nonneg (Φ p - p), (by positivity : (0 : ℝ) ≤ 3 * C_g * h)]
  -- Collar-blended map `Ψ = collarBlendMap L r Φ` fixes `∂Q_L` so `∫_{Q_L} det DΨ = L³`.
  let Ψ := collarBlendMap L r Φ
  have hΨ_c2 : ContDiff ℝ 2 Ψ := contDiff_collarBlendMap hΦ_c2
  have hΨ_int : ∫ x in boxSetND stdBasis3 L, (clmToMat (fderiv ℝ Ψ x)).det = L ^ 3 :=
    integral_det_fderiv_box_3D hL hΨ_c2 (collarBlendMap_eq_id_on_faces hr_pos Φ)
  -- Split `Q_L = Q_{L - 2r} ∪ (Q_L \ Q_{L - 2r})`.
  have hsub_box : boxSetND stdBasis3 (L - 2 * r) ⊆ boxSetND stdBasis3 L :=
    boxSetND_mono_length (by linarith)
  have hmeas_in : MeasurableSet (boxSetND stdBasis3 (L - 2 * r)) :=
    measurableSet_boxSetND stdBasis3 (L - 2 * r)
  have hmeas_out : MeasurableSet (boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r)) :=
    (measurableSet_boxSetND stdBasis3 L).diff hmeas_in
  have hint_Ψ : IntegrableOn (fun x => (clmToMat (fderiv ℝ Ψ x)).det)
      (boxSetND stdBasis3 L) volume :=
    integrableOn_boxSetND_real_ah66 L (continuous_clmToMat_fderiv_ah66 hΨ_c2).matrix_det
  have hsplit_set : boxSetND stdBasis3 L =
      boxSetND stdBasis3 (L - 2 * r) ∪
        (boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r)) :=
    (Set.union_sdiff_cancel hsub_box).symm
  have hdisj : Disjoint (boxSetND stdBasis3 (L - 2 * r))
      (boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r)) :=
    disjoint_sdiff_self_right
  have hsplit_int : ∫ x in boxSetND stdBasis3 L, (clmToMat (fderiv ℝ Ψ x)).det =
      (∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Ψ x)).det) +
      (∫ x in boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r),
        (clmToMat (fderiv ℝ Ψ x)).det) := by
    conv_lhs => rw [hsplit_set]
    exact setIntegral_union hdisj hmeas_out (hint_Ψ.mono_set hsub_box)
      (hint_Ψ.mono_set Set.sdiff_subset)
  -- On `Q_{L - 2r}`, `fderiv Ψ = fderiv Φ`.
  have hinner_eq : ∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Ψ x)).det =
      ∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Φ x)).det := by
    refine setIntegral_congr_fun hmeas_in fun x hx => ?_
    rw [fderiv_collarBlendMap_eq_on_inner hL hr_pos hr_lt hΦ_c2 (boxSetND_subset_closedBox3 _ hx)]
  -- On `Q_L \ Q_{L - 2r}`, `det DΨ ≤ M_col`.
  have hcollar_pt : ∀ x ∈ boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r),
      (clmToMat (fderiv ℝ Ψ x)).det ≤ M_col := fun x ⟨hx_in, hx_out⟩ => by
    obtain ⟨p, hp_B, hp_cl, hxp⟩ := exists_bdry_near_collar_point hfaces_B hx_in hx_out
    have hx_cl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx_in
    have hdist_x : ∀ i : Fin 3, |Φ x i - x i| ≤ D_0 * r := fun i =>
      abs_mollifiedMcShaneMap_sub_id_le hL hδ_pos hCg_pos hh_pos hh_le_r (by linarith)
        hg_cont hK_sub hB_sub hB_ne hconn hdom hdist_le hx_cl hp_B hp_cl hxp i
    have hgrad_x : ∀ i j : Fin 3,
        |fderiv ℝ (fun z => Φ z i) x (EuclideanSpace.single j 1)| ≤ D_1 := fun i j => by
      have h1 := hdir x hx_cl i (EuclideanSpace.single j 1)
      have hx_M : x ∈ closedBox3 M := closedBox3_mono (by linarith) hx_cl
      have h2 := hspd_upper x hx_M (EuclideanSpace.single j 1)
      have he_norm : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
        rw [← stdBasis3_apply_ah66 j]; exact stdBasis3.orthonormal.1 j
      rw [he_norm, mul_one] at h2
      have h3 : (1 + ε) * riemSpeed g x (EuclideanSpace.single j 1) ≤ (1 + ε) * C_g :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      dsimp only [D_1]; nlinarith
    exact (le_abs_self _).trans
      (abs_det_fderiv_collarBlendMap_le hr_pos hD0_nn hD1_nn hΦ_c2 hdist_x hgrad_x)
  have hvol_diff : (volume (boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r))).toReal =
      L ^ 3 - (L - 2 * r) ^ 3 := by
    have hfin : volume (boxSetND stdBasis3 (L - 2 * r)) ≠ ∞ := by
      rw [volume_boxSetND_stdBasis3 (by linarith)]; exact ENNReal.ofReal_ne_top
    rw [measure_sdiff hsub_box hmeas_in.nullMeasurableSet hfin,
      volume_boxSetND_stdBasis3 hL.le, volume_boxSetND_stdBasis3 (by linarith),
      ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) 3), ENNReal.toReal_ofReal]
    have hle : (L - 2 * r) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith
  have hvol_le : L ^ 3 - (L - 2 * r) ^ 3 ≤ 6 * L ^ 2 * r := by
    have hid : L ^ 3 - (L - 2 * r) ^ 3 = 6 * L ^ 2 * r - 4 * r ^ 2 * (3 * L - 2 * r) := by ring
    have hnn : 0 ≤ 4 * r ^ 2 * (3 * L - 2 * r) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hcollar_int : ∫ x in boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r),
      (clmToMat (fderiv ℝ Ψ x)).det ≤ M_col * (6 * L ^ 2 * r) := by
    have hfin_diff : volume (boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono Set.sdiff_subset)
      rw [volume_boxSetND_stdBasis3 hL.le]; exact ENNReal.ofReal_ne_top
    have hmono := setIntegral_mono_on (hint_Ψ.mono_set Set.sdiff_subset)
      (integrableOn_const hfin_diff) hmeas_out hcollar_pt
    rw [setIntegral_const, Measure.real, hvol_diff, smul_eq_mul] at hmono
    calc ∫ x in boxSetND stdBasis3 L \ boxSetND stdBasis3 (L - 2 * r),
          (clmToMat (fderiv ℝ Ψ x)).det
        ≤ (L ^ 3 - (L - 2 * r) ^ 3) * M_col := hmono
      _ = M_col * (L ^ 3 - (L - 2 * r) ^ 3) := mul_comm _ _
      _ ≤ M_col * (6 * L ^ 2 * r) := mul_le_mul_of_nonneg_left hvol_le hMcol_nn
  refine ⟨hΦ_c2, hgrad_quad, hbdry_err, ?_⟩
  linarith

/-- **Unconditional 3D Gromov / Burago–Ivanov Flat Filling-Volume Minimality (Zero `hΦ_c2`):**
for EVERY `L > 0`, EVERY continuous positive-definite Riemannian metric `g` on `ℝ³`, EVERY
`C¹`-path-connected domain `Ω` containing `closedBox3 L` in its interior, and EVERY boundary set
`B ⊆ Ω` containing all six faces of `∂Q_L`, if `d_g ≥ d_{I₃}` on `B × B`, then
$$L^3 \le \mathrm{Vol}(Q_L, g).$$
Proved directly via `C²` mollified McShane maps and collar blending with zero regularity
assumption on `mcshaneExt` and zero Rademacher machinery. -/
theorem gromov_flat_filling_volume_minimality_lipschitz_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : closedBox3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) :
    L ^ 3 ≤ riemVolumeBox L g := by
  obtain ⟨δ_Ω, C_g, M_col, hδ_pos, hCg_pos, hMcol_nn, _, hmaster⟩ :=
    collar_blend_master_estimate hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom
  have hV_nn : 0 ≤ riemVolumeBox L g :=
    setIntegral_nonneg (measurableSet_boxSetND stdBasis3 L) fun _ _ => Real.sqrt_nonneg _
  -- Step 1: for every `ε ∈ (0, 1]`, `L ^ 3 ≤ (1 + ε) ^ 3 * riemVolumeBox L g`.
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → L ^ 3 ≤ (1 + ε) ^ 3 * riemVolumeBox L g := by
    intro ε hε_pos hε_le
    obtain ⟨h₀, hh₀_pos, hEst⟩ := hmaster ε hε_pos hε_le
    refine le_of_forall_pos_le_add fun δ hδ_gt => ?_
    let r : ℝ := min (L / 8) (δ / (6 * L ^ 2 * (M_col + 1)))
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hr_lt : r < L / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let h : ℝ := min r h₀
    have hh_pos : 0 < h := lt_min hr_pos hh₀_pos
    obtain ⟨hΦ_c2, hgrad_quad, _, hlow⟩ := hEst r h hr_pos hr_lt hh_pos (min_le_left _ _)
      (min_le_right _ _)
    set Φ := mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h
    have hdet_le : ∀ x ∈ boxSetND stdBasis3 (L - 2 * r),
        (clmToMat (fderiv ℝ Φ x)).det ≤ (1 + ε) ^ 3 * Real.sqrt (g x).det := fun x hx => by
      have hx_cl : x ∈ closedBox3 L :=
        closedBox3_mono (by linarith) (boxSetND_subset_closedBox3 _ hx)
      let c : ℝ := (1 + ε)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (by linarith)
      let Φs : R3 → R3 := fun z => c • Φ z
      have hΦs_diff : DifferentiableAt ℝ Φs x :=
        (hΦ_c2.differentiable (by norm_num) x).const_smul c
      have hgrad_s : ∀ i : Fin 3,
          dotProduct (gradVec (fun y => Φs y i) x)
            ((g x)⁻¹.mulVec (gradVec (fun y => Φs y i) x)) ≤ 1 := fun i => by
        have hgv : gradVec (fun y => Φs y i) x = c • gradVec (fun y => Φ y i) x := by
          ext k
          have hd_i : DifferentiableAt ℝ (fun y => Φ y i) x :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
              (hΦ_c2.differentiable (by norm_num) x)
          have hsc : fderiv ℝ (fun y => Φs y i) x = c • fderiv ℝ (fun y => Φ y i) x :=
            (hd_i.hasFDerivAt.const_smul c).fderiv
          simp only [gradVec, hsc, smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [hgv, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hq := hgrad_quad x hx_cl i
        have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg c)
        have hc2 : c ^ 2 * (1 + ε) ^ 2 = 1 := by
          dsimp only [c]; field_simp [(by linarith : (1 + ε) ≠ 0)]
        linarith
      have htr := trace_jacobian_le_dim_of_grad_le_one hΦs_diff hgrad_s
      have hhad := (le_abs_self _).trans
        (hadamard_amgm_det_le_sqrt_det (by norm_num) (hg_pd x) htr)
      have hJ_s : clmToMat (fderiv ℝ Φs x) = c • clmToMat (fderiv ℝ Φ x) := by
        ext i j
        have hsc : fderiv ℝ Φs x = c • fderiv ℝ Φ x :=
          ((hΦ_c2.differentiable (by norm_num) x).hasFDerivAt.const_smul c).fderiv
        simp [clmToMat, hsc]
      rw [hJ_s, Matrix.det_smul, Fintype.card_fin] at hhad
      have hmul := mul_le_mul_of_nonneg_left hhad (pow_nonneg (by linarith : 0 ≤ 1 + ε) 3)
      have hcancel : (1 + ε) ^ 3 * (c ^ 3 * (clmToMat (fderiv ℝ Φ x)).det) =
          (clmToMat (fderiv ℝ Φ x)).det := by
        dsimp only [c]; field_simp [(by linarith : (1 + ε) ≠ 0)]
      linarith
    have hint_det : IntegrableOn (fun x => (clmToMat (fderiv ℝ Φ x)).det)
        (boxSetND stdBasis3 (L - 2 * r)) volume :=
      integrableOn_boxSetND_real_ah66 _ (continuous_clmToMat_fderiv_ah66 hΦ_c2).matrix_det
    have hint_vol_L : IntegrableOn (fun x => Real.sqrt (g x).det)
        (boxSetND stdBasis3 L) volume :=
      integrableOn_boxSetND_real_ah66 L (Real.continuous_sqrt.comp hg_cont.matrix_det)
    have hint_vol_in : IntegrableOn (fun x => (1 + ε) ^ 3 * Real.sqrt (g x).det)
        (boxSetND stdBasis3 (L - 2 * r)) volume :=
      (hint_vol_L.mono_set (boxSetND_mono_length (by linarith))).const_mul _
    have hint_le : ∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Φ x)).det ≤
        (1 + ε) ^ 3 * riemVolumeBox L g := by
      calc ∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Φ x)).det
          ≤ ∫ x in boxSetND stdBasis3 (L - 2 * r), (1 + ε) ^ 3 * Real.sqrt (g x).det :=
            setIntegral_mono_on hint_det hint_vol_in
              (measurableSet_boxSetND stdBasis3 (L - 2 * r)) hdet_le
        _ = (1 + ε) ^ 3 * ∫ x in boxSetND stdBasis3 (L - 2 * r), Real.sqrt (g x).det :=
            integral_const_mul _ _
        _ ≤ (1 + ε) ^ 3 * riemVolumeBox L g := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_mono_set hint_vol_L
              (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
              (MeasureTheory.ae_subset.mpr (by
                rw [Set.sdiff_eq_empty.mpr (boxSetND_mono_length (by linarith)), measure_empty]))
    have hrem : M_col * (6 * L ^ 2 * r) ≤ δ := by
      have hr2 : r ≤ δ / (6 * L ^ 2 * (M_col + 1)) := min_le_right _ _
      have hpos : 0 < 6 * L ^ 2 * (M_col + 1) := by positivity
      have hmul : 6 * L ^ 2 * (M_col + 1) * r ≤ δ := by
        have := mul_le_mul_of_nonneg_left hr2 hpos.le
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      nlinarith
    linarith
  -- Step 2: send `ε → 0⁺` via `le_of_forall_pos_le_add`.
  refine le_of_forall_pos_le_add fun δ hδ_gt => ?_
  let ε : ℝ := min 1 (δ / (7 * (riemVolumeBox L g + 1)))
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have h1 := hε_bound ε hε_pos hε_le1
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith
  have hcube : (1 + ε) ^ 3 ≤ 1 + 7 * ε := by nlinarith
  have h7ε : 7 * ε * riemVolumeBox L g ≤ δ := by
    have hε2 : ε ≤ δ / (7 * (riemVolumeBox L g + 1)) := min_le_right _ _
    have hden : 0 < 7 * (riemVolumeBox L g + 1) := by positivity
    have hmul : 7 * (riemVolumeBox L g + 1) * ε ≤ δ := by
      have := mul_le_mul_of_nonneg_left hε2 hden.le
      rwa [mul_div_cancel₀ _ hden.ne'] at this
    nlinarith
  have hprod : (1 + ε) ^ 3 * riemVolumeBox L g ≤ (1 + 7 * ε) * riemVolumeBox L g :=
    mul_le_mul_of_nonneg_right hcube hV_nn
  linarith

end CollarBlendingAndMinimality

/-! ## Section 4: Unconditional Quantitative Intrinsic `L²` Stability & Grand Capstone -/

section UnconditionalQuantitativeStabilityAndCapstone

private theorem stability_rhs_algebra {K_c V L c M_col r ε η : ℝ}
    (hKc : 0 < K_c) (hL : 0 < L) (hMcol : 0 ≤ M_col) (hr : 0 < r)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hc_eq : c = (1 + ε)⁻¹)
    (hε_η : ε ≤ η / (14 * K_c * L ^ 3 + 1))
    (hr_η : r ≤ η / (12 * K_c * (M_col + 1) * L ^ 2 + 1))
    {I_vol I_det : ℝ} (hvol_le : I_vol ≤ V)
    (hdet_ge : c ^ 3 * (L ^ 3 - M_col * (6 * L ^ 2 * r)) ≤ I_det) :
    K_c * (I_vol - I_det) ≤ K_c * (V - L ^ 3) + η := by
  have hc_pos : 0 < c := by rw [hc_eq]; exact inv_pos.mpr (by linarith)
  have hc_le1 : c ≤ 1 := by rw [hc_eq]; exact inv_le_one_of_one_le₀ (by linarith)
  have h1mc3 : 1 - c ^ 3 ≤ 7 * ε := by
    have heq : 1 - c ^ 3 = ((1 + ε) ^ 3 - 1) / (1 + ε) ^ 3 := by
      rw [hc_eq]; field_simp [(by linarith : (1 + ε) ≠ 0)]
    rw [heq]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hε3 : ε ^ 3 ≤ ε := by nlinarith
    have hnum : (1 + ε) ^ 3 - 1 ≤ 7 * ε := by nlinarith
    have hden : 1 ≤ (1 + ε) ^ 3 := one_le_pow₀ (by linarith)
    exact (div_le_self (by nlinarith) hden).trans hnum
  have hc3_le1 : c ^ 3 ≤ 1 := pow_le_one₀ hc_pos.le hc_le1
  have ht1 : K_c * ((1 - c ^ 3) * L ^ 3) ≤ η / 2 := by
    have hden : 0 < 14 * K_c * L ^ 3 + 1 := by positivity
    have hmul : (14 * K_c * L ^ 3 + 1) * ε ≤ η := by
      have := mul_le_mul_of_nonneg_left hε_η hden.le
      rwa [mul_div_cancel₀ _ hden.ne'] at this
    have hle1 : K_c * ((1 - c ^ 3) * L ^ 3) ≤ K_c * (7 * ε * L ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1mc3 (by positivity)) hKc.le
    nlinarith
  have ht2 : K_c * (c ^ 3 * (M_col * (6 * L ^ 2 * r))) ≤ η / 2 := by
    have hden : 0 < 12 * K_c * (M_col + 1) * L ^ 2 + 1 := by positivity
    have hmul : (12 * K_c * (M_col + 1) * L ^ 2 + 1) * r ≤ η := by
      have := mul_le_mul_of_nonneg_left hr_η hden.le
      rwa [mul_div_cancel₀ _ hden.ne'] at this
    have hle1 : c ^ 3 * (M_col * (6 * L ^ 2 * r)) ≤ 1 * (M_col * (6 * L ^ 2 * r)) :=
      mul_le_mul_of_nonneg_right hc3_le1 (by positivity)
    have hle2 : K_c * (c ^ 3 * (M_col * (6 * L ^ 2 * r))) ≤
        K_c * (M_col * (6 * L ^ 2 * r)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKc.le
    nlinarith
  have hgap : V - c ^ 3 * (L ^ 3 - M_col * (6 * L ^ 2 * r)) =
      (V - L ^ 3) + (1 - c ^ 3) * L ^ 3 + c ^ 3 * (M_col * (6 * L ^ 2 * r)) := by ring
  have hle_diff : I_vol - I_det ≤ V - c ^ 3 * (L ^ 3 - M_col * (6 * L ^ 2 * r)) := by linarith
  have hmul_K := mul_le_mul_of_nonneg_left hle_diff hKc.le
  rw [hgap] at hmul_K
  linarith

/-- **Unconditional Compactness-Free Quantitative `L²` Stability (Zero `hΦ_c2`):**
under the boundary-distance dominance `‖p - q‖ ≤ d_g(p, q)` on `B × B` alone (with ZERO regularity
assumption on `mcshaneExt`), for EVERY `η > 0`, there exist an arbitrarily small collar width
`0 < r < min η (L / 4)` and a `ContDiff ℝ 2` strictly `g`-1-Lipschitz map `Φ : R3 → R3` on
`closedBox3 L` such that:
1. `‖Φ p - p‖ ≤ η` for every boundary point `p ∈ B ∩ closedBox3 L`;
2. `∫_{Q_{L - 2r}} metricPullbackDefect(g(x), DΦ(x)) √(det g(x)) dx ≤
    6 (√3 + 1)² (Vol(Q_L, g) - L³) + η`. -/
theorem gromov_flat_filling_quantitative_stability_lipschitz_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : closedBox3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℝ) (Φ : R3 → R3),
      0 < r ∧ r < min η (L / 4) ∧
      ContDiff ℝ 2 Φ ∧
      (∀ x ∈ closedBox3 L, ∀ i : Fin 3,
        dotProduct (gradVec (fun y => Φ y i) x)
          ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) ∧
      (∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ η) ∧
      ∫ x in boxSetND stdBasis3 (L - 2 * r),
          metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
        6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3) + η := by
  obtain ⟨δ_Ω, C_g, M_col, hδ_pos, hCg_pos, hMcol_nn, _, hmaster⟩ :=
    collar_blend_master_estimate hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom
  let K_c : ℝ := 6 * (Real.sqrt 3 + 1) ^ 2
  have hKc_pos : 0 < K_c := by dsimp only [K_c]; positivity
  let ε : ℝ := min 1 (min (η / (14 * K_c * L ^ 3 + 1)) (η / (Real.sqrt 3 * L + 1)))
  have hε_pos : 0 < ε := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨h₀, hh₀_pos, hEst⟩ := hmaster ε hε_pos hε_le1
  let r : ℝ := min (η / 2) (min (L / 8) (η / (12 * K_c * (M_col + 1) * L ^ 2 + 1)))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr_lt : r < min η (L / 4) := lt_min
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hr_lt_L4 : r < L / 4 := lt_of_lt_of_le hr_lt (min_le_right _ _)
  let h : ℝ := min r (min h₀ (η / (6 * C_g + 1)))
  have hh_pos : 0 < h := lt_min hr_pos (lt_min hh₀_pos (by positivity))
  have hh_le_r : h ≤ r := min_le_left _ _
  have hh_le_h₀ : h ≤ h₀ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨hΦ0_c2, hgrad_quad, hbdry_err0, hlow⟩ := hEst r h hr_pos hr_lt_L4 hh_pos hh_le_r hh_le_h₀
  set Φ₀ := mollifiedMcShaneMap Ω B g (L + 4 * δ_Ω) h
  let c : ℝ := (1 + ε)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let Φ : R3 → R3 := fun z => c • Φ₀ z
  have hΦ_c2 : ContDiff ℝ 2 Φ := hΦ0_c2.const_smul c
  have hgrad_1 : ∀ x ∈ closedBox3 L, ∀ i : Fin 3,
      dotProduct (gradVec (fun y => Φ y i) x)
        ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1 := fun x hx i => by
    have hgv : gradVec (fun y => Φ y i) x = c • gradVec (fun y => Φ₀ y i) x := by
      ext k
      have hd_i : DifferentiableAt ℝ (fun y => Φ₀ y i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
          (hΦ0_c2.differentiable (by norm_num) x)
      have hsc : fderiv ℝ (fun y => Φ y i) x = c • fderiv ℝ (fun y => Φ₀ y i) x :=
        (hd_i.hasFDerivAt.const_smul c).fderiv
      simp only [gradVec, hsc, smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [hgv, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hq := hgrad_quad x hx i
    have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg c)
    have hc2 : c ^ 2 * (1 + ε) ^ 2 = 1 := by
      dsimp only [c]; field_simp [(by linarith : (1 + ε) ≠ 0)]
    linarith
  have hbdry_err : ∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ η := fun p hp => by
    have hp_norm : ‖p‖ ≤ Real.sqrt 3 * (L / 2) := by
      have hsq : ‖p‖ ^ 2 ≤ (Real.sqrt 3 * (L / 2)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ i : Fin 3, ‖p i‖ ^ 2 ≤ ∑ _i : Fin 3, (L / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            have hpi : |p i| ≤ L / 2 := abs_le.mpr ⟨by linarith [(hp.2 i).1], (hp.2 i).2⟩
            exact pow_le_pow_left₀ (abs_nonneg _) hpi 2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hsum
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      nlinarith [norm_nonneg p, (by positivity : 0 ≤ Real.sqrt 3 * (L / 2))]
    have hsplit : Φ p - p = c • (Φ₀ p - p) + (c - 1) • p := by
      dsimp only [Φ]; rw [smul_sub, sub_smul, one_smul]; abel
    have h1mc : |c - 1| ≤ ε := by
      have hneg : c - 1 = -(ε / (1 + ε)) := by
        dsimp only [c]; field_simp [(by linarith : (1 + ε) ≠ 0)]; ring
      rw [hneg, abs_neg, abs_of_pos (by positivity)]
      exact div_le_self hε_pos.le (by linarith)
    have hterm1 : ‖c • (Φ₀ p - p)‖ ≤ η / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      have hle := hbdry_err0 p hp
      have hh_η : h ≤ η / (6 * C_g + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have hden : 0 < 6 * C_g + 1 := by positivity
      have hmul : (6 * C_g + 1) * h ≤ η := by
        have := mul_le_mul_of_nonneg_left hh_η hden.le
        rwa [mul_div_cancel₀ _ hden.ne'] at this
      have h3c : 3 * C_g * h ≤ η / 2 := by nlinarith
      calc c * ‖Φ₀ p - p‖ ≤ 1 * (3 * C_g * h) :=
            mul_le_mul hc_le1 hle (norm_nonneg _) zero_le_one
        _ ≤ η / 2 := by linarith
    have hterm2 : ‖(c - 1) • p‖ ≤ η / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hε_η : ε ≤ η / (Real.sqrt 3 * L + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have hden : 0 < Real.sqrt 3 * L + 1 := by positivity
      have hmul : (Real.sqrt 3 * L + 1) * ε ≤ η := by
        have := mul_le_mul_of_nonneg_left hε_η hden.le
        rwa [mul_div_cancel₀ _ hden.ne'] at this
      have hprod : ε * (Real.sqrt 3 * (L / 2)) ≤ η / 2 := by nlinarith
      calc |c - 1| * ‖p‖ ≤ ε * (Real.sqrt 3 * (L / 2)) :=
            mul_le_mul h1mc hp_norm (norm_nonneg p) hε_pos.le
        _ ≤ η / 2 := hprod
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  -- Pointwise spectral AM-GM defect bound on `Q_{L - 2r}`.
  have hc_J : Continuous (fun x => clmToMat (fderiv ℝ Φ x)) := continuous_clmToMat_fderiv_ah66 hΦ_c2
  have hc_ginv : Continuous (fun x => (g x)⁻¹) := by
    have heq : (fun x => (g x)⁻¹) = fun x => ((g x).det)⁻¹ • (g x).adjugate := by
      ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hg_cont.matrix_det.inv₀ fun x => (hg_pd x).det_pos.ne').smul hg_cont.matrix_adjugate
  have hc_def : Continuous (fun x => metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x))) := by
    unfold metricPullbackDefect
    have hc_X : Continuous (fun x =>
        (g x)⁻¹ * ((clmToMat (fderiv ℝ Φ x))ᵀ * clmToMat (fderiv ℝ Φ x) - g x)) :=
      hc_ginv.mul ((hc_J.matrix_transpose.mul hc_J).sub hg_cont)
    exact (hc_X.mul hc_X).matrix_trace
  have hc_vol : Continuous (fun x => Real.sqrt (g x).det) :=
    Real.continuous_sqrt.comp hg_cont.matrix_det
  have hint_lhs : IntegrableOn (fun x =>
      metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det)
      (boxSetND stdBasis3 (L - 2 * r)) volume :=
    integrableOn_boxSetND_real_ah66 _ (hc_def.mul hc_vol)
  have hint_vol_L : IntegrableOn (fun x => Real.sqrt (g x).det) (boxSetND stdBasis3 L) volume :=
    integrableOn_boxSetND_real_ah66 L hc_vol
  have hint_vol_in : IntegrableOn (fun x => Real.sqrt (g x).det)
      (boxSetND stdBasis3 (L - 2 * r)) volume :=
    hint_vol_L.mono_set (boxSetND_mono_length (by linarith))
  have hint_det_in : IntegrableOn (fun x => (clmToMat (fderiv ℝ Φ x)).det)
      (boxSetND stdBasis3 (L - 2 * r)) volume :=
    integrableOn_boxSetND_real_ah66 _ hc_J.matrix_det
  have hint_rhs : IntegrableOn (fun x =>
      K_c * (Real.sqrt (g x).det - (clmToMat (fderiv ℝ Φ x)).det))
      (boxSetND stdBasis3 (L - 2 * r)) volume :=
    (hint_vol_in.sub hint_det_in).const_mul K_c
  have hmono : ∫ x in boxSetND stdBasis3 (L - 2 * r),
        metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
      ∫ x in boxSetND stdBasis3 (L - 2 * r),
        K_c * (Real.sqrt (g x).det - (clmToMat (fderiv ℝ Φ x)).det) := by
    refine setIntegral_mono_on hint_lhs hint_rhs
      (measurableSet_boxSetND stdBasis3 (L - 2 * r)) fun x hx => ?_
    have hx_cl : x ∈ closedBox3 L :=
      closedBox3_mono (by linarith) (boxSetND_subset_closedBox3 _ hx)
    have htr := trace_jacobian_le_dim_of_grad_le_one
      (hΦ_c2.differentiable (by norm_num) x) (hgrad_1 x hx_cl)
    have hq := quantitative_spectral_amgm_defect_ND (d := 3) (by norm_num) (hg_pd x) htr
    simpa [K_c, show (2 : ℝ) * (3 : ℝ) = 6 by norm_num] using hq
  have hdet_scale : ∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Φ x)).det =
      c ^ 3 * ∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Φ₀ x)).det := by
    have hcongr : ∀ x : R3, (clmToMat (fderiv ℝ Φ x)).det =
        c ^ 3 * (clmToMat (fderiv ℝ Φ₀ x)).det := fun x => by
      have hJ : clmToMat (fderiv ℝ Φ x) = c • clmToMat (fderiv ℝ Φ₀ x) := by
        ext i j
        have hsc : fderiv ℝ Φ x = c • fderiv ℝ Φ₀ x :=
          ((hΦ0_c2.differentiable (by norm_num) x).hasFDerivAt.const_smul c).fderiv
        simp [clmToMat, hsc]
      rw [hJ, Matrix.det_smul, Fintype.card_fin]
    simp_rw [hcongr]
    exact integral_const_mul _ _
  have hvol_in_le : ∫ x in boxSetND stdBasis3 (L - 2 * r), Real.sqrt (g x).det ≤
      riemVolumeBox L g :=
    setIntegral_mono_set hint_vol_L (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (MeasureTheory.ae_subset.mpr (by
        rw [Set.sdiff_eq_empty.mpr (boxSetND_mono_length (by linarith)), measure_empty]))
  have hdet_in_ge : c ^ 3 * (L ^ 3 - M_col * (6 * L ^ 2 * r)) ≤
      ∫ x in boxSetND stdBasis3 (L - 2 * r), (clmToMat (fderiv ℝ Φ x)).det := by
    rw [hdet_scale]
    exact mul_le_mul_of_nonneg_left hlow (pow_nonneg hc_pos.le 3)
  have hrhs_eval : ∫ x in boxSetND stdBasis3 (L - 2 * r),
        K_c * (Real.sqrt (g x).det - (clmToMat (fderiv ℝ Φ x)).det) ≤
      K_c * (riemVolumeBox L g - L ^ 3) + η := by
    rw [integral_const_mul, integral_sub hint_vol_in hint_det_in]
    exact stability_rhs_algebra hKc_pos hL hMcol_nn hr_pos hε_pos hε_le1 rfl
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
      hvol_in_le hdet_in_ge
  exact ⟨r, Φ, hr_pos, hr_lt, hΦ_c2, hgrad_1, hbdry_err, hmono.trans hrhs_eval⟩

/-- **Unconditional `C²` `η`-Approximate Isometries at Equality `Vol(Q_L, g) = L³` (Zero `hΦ_c2`):**
whenever `d_g ≥ d_{I₃}` on `B × B` and `Vol(Q_L, g) = L³`, for EVERY `η > 0` there exist
`0 < r < min η (L / 4)` and a strictly `g`-1-Lipschitz `ContDiff ℝ 2` map `Φ : R3 → R3` on
`closedBox3 L` with `sup_{B ∩ closedBox3 L} ‖Φ - id‖ ≤ η` and intrinsic `L²` metric pullback
defect `≤ η` on `Q_{L - 2r}`. -/
theorem gromov_flat_filling_approx_isometry_lipschitz_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : closedBox3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hvol : riemVolumeBox L g = L ^ 3)
    {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℝ) (Φ : R3 → R3),
      0 < r ∧ r < min η (L / 4) ∧
      ContDiff ℝ 2 Φ ∧
      (∀ x ∈ closedBox3 L, ∀ i : Fin 3,
        dotProduct (gradVec (fun y => Φ y i) x)
          ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) ∧
      (∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ η) ∧
      ∫ x in boxSetND stdBasis3 (L - 2 * r),
          metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤ η := by
  obtain ⟨r, Φ, hr_pos, hr_lt, hΦ_c2, hgrad, hbdry, hstab⟩ :=
    gromov_flat_filling_quantitative_stability_lipschitz_3D hL hg_cont hg_pd hQ_sub_int hB_sub
      hfaces_B hconn hdom hη
  rw [hvol, sub_self, mul_zero, zero_add] at hstab
  exact ⟨r, Φ, hr_pos, hr_lt, hΦ_c2, hgrad, hbdry, hstab⟩

/-- Non-vacuous Euclidean cube witness satisfying all hypotheses of
`gromov_flat_filling_volume_minimality_lipschitz_3D` with equality `Vol(Q_L, I₃) = L³`. -/
theorem euclidean_cube_filling_witness {L : ℝ} (hL : 0 < L) :
    let g : AnisoMatR 3 := fun _ => 1
    let Ω : Set R3 := Set.univ
    let B : Set R3 := closedBox3 L
    Continuous g ∧ (∀ x, (g x).PosDef) ∧
    closedBox3 L ⊆ interior Ω ∧ B ⊆ Ω ∧
    (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B) ∧
    (∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ) ∧
    (∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) ∧
    riemVolumeBox L g = L ^ 3 := by
  intro g Ω B
  have hbp_mem : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ),
      -L / 2 ≤ s → s ≤ L / 2 → y ∈ boxCube 2 L → boxPoint stdBasis3 j s y ∈ closedBox3 L :=
    fun j s y hlo hhi hy m => by
      refine Fin.succAboveCases j ?_ ?_ m
      · have h := boxPoint_inner_same stdBasis3 j s y
        rw [inner_stdBasis3_eq] at h; rw [h]; exact ⟨hlo, hhi⟩
      · intro k
        have h := boxPoint_inner_succAbove stdBasis3 j s y k
        rw [inner_stdBasis3_eq] at h; rw [h]
        have hyk := hy k (Set.mem_univ k)
        exact ⟨hyk.1.le, hyk.2⟩
  have hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q := fun p _ q _ => by
    unfold riemDist
    have hne : ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ}).Nonempty := by
      refine ⟨_, ⟨fun t => p + t • (q - p), ⟨by simp, by simp, fun _ _ => Set.mem_univ _,
        contDiff_const.add (contDiff_id.smul contDiff_const)⟩, rfl⟩⟩
    refine le_csInf hne ?_
    rintro _ ⟨γ, ⟨h0, h1, -, hγ⟩, rfl⟩
    have hspd_eq : ∀ t : ℝ, riemSpeed g (γ t) (deriv γ t) = ‖deriv γ t‖ := fun t => by
      unfold riemSpeed g
      simp only [Matrix.one_mulVec]
      have hdot : dotProduct (deriv γ t).ofLp (deriv γ t).ofLp = ‖deriv γ t‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Real.norm_eq_abs, sq_abs]
        exact Finset.sum_congr rfl fun _ _ => (sq _).symm
      rw [hdot, Real.sqrt_sq (norm_nonneg _)]
    unfold riemCurveLen
    simp_rw [hspd_eq]
    have hftc : γ 1 - γ 0 = ∫ t in (0 : ℝ)..1, deriv γ t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hγ.differentiable one_ne_zero t).hasDerivAt)
        ((contDiff_one_iff_deriv.mp hγ).2.intervalIntegrable 0 1)).symm
    calc ‖p - q‖ = ‖γ 1 - γ 0‖ := by rw [h0, h1, norm_sub_rev]
      _ = ‖∫ t in (0 : ℝ)..1, deriv γ t‖ := by rw [hftc]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hvol : riemVolumeBox L g = L ^ 3 := by
    unfold riemVolumeBox g
    simp only [Matrix.det_one, Real.sqrt_one, setIntegral_const, Measure.real,
      volume_boxSetND_stdBasis3 hL.le, smul_eq_mul, mul_one]
    exact ENNReal.toReal_ofReal (by positivity)
  refine ⟨continuous_const, fun _ => Matrix.PosDef.one, by simp [Ω], Set.subset_univ _,
    fun j y hy => ⟨hbp_mem j (L / 2) y (by linarith) le_rfl hy,
      hbp_mem j (-L / 2) y le_rfl (by linarith) hy⟩,
    fun a _ b _ => ⟨fun t => a + t • (b - a), by simp, by simp, fun _ _ => Set.mem_univ _,
      contDiff_const.add (contDiff_id.smul contDiff_const)⟩,
    hdom, hvol⟩

/-- **Grand Capstone (AH66): Unconditional 3D Gromov / Burago–Ivanov Flat Filling-Volume
Minimality & Quantitative Stability for Raw Lipschitz McShane Extensions (Zero `hΦ_c2`):**
bundles all four pillars in one self-contained theorem:
1. Unconditional filling-volume minimality `L³ ≤ Vol(Q_L, g)` from `‖p - q‖ ≤ d_g(p, q)` on `B × B`
   with ZERO `C²` hypothesis on `mcshaneExt`;
2. Unconditional compactness-free quantitative intrinsic `L²` stability on inner cubes `Q_{L - 2r}`
   with explicit constant `6 (√3 + 1)²` via strictly `g`-1-Lipschitz `C²` maps `Φ`;
3. Unconditional `C²` `η`-approximate isometries at equality `Vol(Q_L, g) = L³`;
4. Non-vacuous Euclidean cube witness (`g = I₃`, `Vol(Q_L, I₃) = L³`). -/
theorem gromov_flat_filling_lipschitz_3D_capstone :
    (∀ {L : ℝ}, 0 < L → ∀ {Ω B : Set R3} {g : AnisoMatR 3},
      Continuous g → (∀ x, (g x).PosDef) →
      closedBox3 L ⊆ interior Ω → B ⊆ Ω →
      (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
        boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B) →
      (∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ) →
      (∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) →
      L ^ 3 ≤ riemVolumeBox L g) ∧
    (∀ {L : ℝ}, 0 < L → ∀ {Ω B : Set R3} {g : AnisoMatR 3},
      Continuous g → (∀ x, (g x).PosDef) →
      closedBox3 L ⊆ interior Ω → B ⊆ Ω →
      (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
        boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B) →
      (∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ) →
      (∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) →
      ∀ {η : ℝ}, 0 < η →
      ∃ (r : ℝ) (Φ : R3 → R3),
        0 < r ∧ r < min η (L / 4) ∧
        ContDiff ℝ 2 Φ ∧
        (∀ x ∈ closedBox3 L, ∀ i : Fin 3,
          dotProduct (gradVec (fun y => Φ y i) x)
            ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) ∧
        (∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ η) ∧
        ∫ x in boxSetND stdBasis3 (L - 2 * r),
            metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
          6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3) + η) ∧
    (∀ {L : ℝ}, 0 < L → ∀ {Ω B : Set R3} {g : AnisoMatR 3},
      Continuous g → (∀ x, (g x).PosDef) →
      closedBox3 L ⊆ interior Ω → B ⊆ Ω →
      (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
        boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B) →
      (∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ) →
      (∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) →
      riemVolumeBox L g = L ^ 3 →
      ∀ {η : ℝ}, 0 < η →
      ∃ (r : ℝ) (Φ : R3 → R3),
        0 < r ∧ r < min η (L / 4) ∧
        ContDiff ℝ 2 Φ ∧
        (∀ x ∈ closedBox3 L, ∀ i : Fin 3,
          dotProduct (gradVec (fun y => Φ y i) x)
            ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) ∧
        (∀ p ∈ B ∩ closedBox3 L, ‖Φ p - p‖ ≤ η) ∧
        ∫ x in boxSetND stdBasis3 (L - 2 * r),
            metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤ η) ∧
    (∀ {L : ℝ}, 0 < L →
      let g : AnisoMatR 3 := fun _ => 1
      let Ω : Set R3 := Set.univ
      let B : Set R3 := closedBox3 L
      Continuous g ∧ (∀ x, (g x).PosDef) ∧
      closedBox3 L ⊆ interior Ω ∧ B ⊆ Ω ∧
      (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
        boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B) ∧
      (∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ) ∧
      (∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) ∧
      riemVolumeBox L g = L ^ 3) :=
  ⟨fun {_} hL {_ _ _} hg hpd hQ hB hf hc hdom =>
      gromov_flat_filling_volume_minimality_lipschitz_3D hL hg hpd hQ hB hf hc hdom,
   fun {_} hL {_ _ _} hg hpd hQ hB hf hc hdom {_} hη =>
      gromov_flat_filling_quantitative_stability_lipschitz_3D hL hg hpd hQ hB hf hc hdom hη,
   fun {_} hL {_ _ _} hg hpd hQ hB hf hc hdom hvol {_} hη =>
      gromov_flat_filling_approx_isometry_lipschitz_3D hL hg hpd hQ hB hf hc hdom hvol hη,
   fun {_} hL => euclidean_cube_filling_witness hL⟩

end UnconditionalQuantitativeStabilityAndCapstone

end MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D
