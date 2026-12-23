/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import MathlibExt.Analysis.Scattering.SchifferPompeiuProblem
public import MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D

/-!
# Williams Corner Obstruction for Schiffer's Conjecture and Pompeiu's Problem (`AH63`)

Formalizes the unconditional **Williams (1976) / Brown–Schreiber–Taylor (1973)** geometric
obstruction proving that bounded measurable domains in `ℝ²` or `ℝ³` with a protruding corner
cannot have ANY Schiffer Fourier zero-sphere `HasSchifferZeroSphere Ω k` (`k > 0`) — and hence
cannot possess any Schiffer overdetermined Neumann eigenfunction:

1. **Section 1 — Complex-Variety Continuation of `domainFourier` (`∀ d : ℕ`):**
   - `domainFourierComplex Ω ξc := ∫_{x ∈ Ω} cgoPlaneWaveND ξc x`.
   - `hasSchifferZeroSphere_implies_zero_variety_ND`: for ANY dimension `d : ℕ`, ANY bounded
     measurable domain `Ω ⊆ closedBall (0 : Rd d) R`, and ANY `k > 0`, `HasSchifferZeroSphere Ω k`
     implies `domainFourierComplex Ω ξc = 0` on the ENTIRE complex Helmholtz variety
     `{ξc : ComplexVec d | cdotND ξc ξc = k²}`, proved unconditionally via 1D entire continuation
     along `F(z) = ∫_Ω exp(i k (cos z ⟨x, e₁⟩ + sin z ⟨x, e₂⟩)) dx` evaluated at
     `z = i arsinh(‖ξc.im‖ / k)`.
2. **Section 2 — Unconditional 2D Corner Obstruction for EVERY Convex Angle `α ∈ (0, π)`:**
   - `wedgeCLM2D α`, `wedge2D α`, `wedgeCorner2D α δ`, and `HasConvexCorner2D Ω x₀ U α δ`.
   - `integral_wedge2D_cgo`: exact closed-form sector Laplace integral
     `∫_{wedge2D α} cgoPlaneWaveND (wedgeCgoVec2D α k τ) = sin α / (τ² + k² sin²(α/2))`.
   - `convex_corner_domain_2D_complex_variety_lower_bound`: explicit
     `exp(-τ ‖x₀‖) * sin α / (4 τ²)` lower bound on `‖domainFourierComplex Ω ξc‖`.
   - `convex_corner_domain_2D_no_schiffer_zero_sphere`: UNCONDITIONAL `¬ HasSchifferZeroSphere Ω k`
     for EVERY bounded measurable 2D domain with ANY protruding convex corner angle `α ∈ (0, π)`,
     plus concrete witness `equilateralTriangle2D_no_schiffer_zero_sphere` (`α = π / 3`).
3. **Section 3 — Unconditional 3D Corner Obstruction (Right Corners & Arbitrary Dihedral Angles
   `α ∈ (0, π)`):**
   - `HasRightCorner3D Ω x₀ U δ` and `right_corner_domain_3D_no_schiffer_zero_sphere` via
     `ExplicitCornerScattering3D.norm_integral_shiftedCorner_cgo_lower_bound` (`1 / (2 τ³)`).
   - `wedgeCLM3D α`, `wedge3D α`, `HasDihedralCorner3D Ω x₀ U α δ`, exact 3D prismatic Laplace
     integral `integral_wedge3D_cgo`, explicit `exp(-τ ‖x₀‖) * sin α / (4 τ³)` lower bound, and
     unconditional `dihedral_corner_domain_3D_no_schiffer_zero_sphere` for EVERY dihedral angle
     `α ∈ (0, π)`.
   - Concrete witnesses & PDE consequences: `boxSetND_hasRightCorner3D`,
     `box_no_schiffer_overdetermined_3D_via_corner`, and
     `triangularPrism3D_no_schiffer_zero_sphere` (a non-box 3D domain with `α = π / 3`).
4. **Section 4 — Unified Capstone (`schiffer_corner_obstruction_capstone`).**
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Real Complex Set Metric Laplacian
open scoped BigOperators InnerProductSpace ENNReal

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D
  (norm_cos_le_exp_abs_im norm_sin_le_exp_abs_im)
open MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D
open MathlibExt.Analysis.Scattering.SchifferPompeiuProblem

namespace MathlibExt.Analysis.Scattering.SchifferCornerObstruction

/-! ## Section 1: Complex-Variety Continuation of `domainFourier` -/

section ComplexVarietyContinuation

/-- Complexified domain Fourier transform on `ℝᵈ` evaluated at a complex wavevector
`ξc : ComplexVec d`: `domainFourierComplex Ω ξc = ∫_{x ∈ Ω} exp(i ξc · x) dx`. -/
def domainFourierComplex {d : ℕ} (Ω : Set (Rd d)) (ξc : ComplexVec d) : ℂ :=
  ∫ x in Ω, cgoPlaneWaveND ξc x

/-- At a real wavevector `⟨-ζ, 0⟩`, `domainFourierComplex` coincides with `domainFourier`. -/
theorem domainFourierComplex_real_eq {d : ℕ} (Ω : Set (Rd d)) (ζ : Rd d) :
    domainFourierComplex Ω ⟨-ζ, 0⟩ = domainFourier Ω ζ := by
  unfold domainFourierComplex domainFourier
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [cgoPlaneWaveND, evalRND]
  rw [inner_neg_left, inner_zero_left, real_inner_comm]
  congr 1; push_cast; ring

/-- Rotate a `ComplexVec d` by an orthogonal linear isometry `O : Rd d ≃ₗᵢ[ℝ] Rd d`. -/
def mapComplexVecND {d : ℕ} (O : Rd d ≃ₗᵢ[ℝ] Rd d) (ξc : ComplexVec d) : ComplexVec d where
  re := O ξc.re
  im := O ξc.im

theorem cdotND_mapComplexVecND_self {d : ℕ} (O : Rd d ≃ₗᵢ[ℝ] Rd d) (ξc : ComplexVec d) :
    cdotND (mapComplexVecND O ξc) (mapComplexVecND O ξc) = cdotND ξc ξc := by
  rw [cdotND_self, cdotND_self]
  simp [mapComplexVecND, O.norm_map, O.inner_map_map]

/-- Rigid-motion equivariance of `domainFourierComplex` under `y = a + O x`. -/
theorem domainFourierComplex_rigidMotion {d : ℕ} (Ω : Set (Rd d))
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) (a : Rd d) (ξc : ComplexVec d) :
    domainFourierComplex ((fun x => a + O x) '' Ω) ξc =
      Complex.exp (Complex.I * evalRND ξc a) *
        domainFourierComplex Ω (mapComplexVecND O.symm ξc) := by
  unfold domainFourierComplex
  rw [setIntegral_rigidMotion Ω O a, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [cgoPlaneWaveND, evalRND, mapComplexVecND]
  rw [← Complex.exp_add]
  congr 1
  have h1 : ⟪ξc.re, a + O x⟫_ℝ = ⟪ξc.re, a⟫_ℝ + ⟪O.symm ξc.re, x⟫_ℝ := by
    rw [inner_add_right]
    congr 1
    simpa [LinearIsometryEquiv.apply_symm_apply] using O.inner_map_map (O.symm ξc.re) x
  have h2 : ⟪ξc.im, a + O x⟫_ℝ = ⟪ξc.im, a⟫_ℝ + ⟪O.symm ξc.im, x⟫_ℝ := by
    rw [inner_add_right]
    congr 1
    simpa [LinearIsometryEquiv.apply_symm_apply] using O.inner_map_map (O.symm ξc.im) x
  rw [h1, h2]; push_cast; ring

/-- Helper: 1D complex Fourier-circle profile
`F(z) = ∫_{x ∈ Ω} exp(i k (cos z ⟨x, e₁⟩ + sin z ⟨x, e₂⟩)) dx` is entire on `ℂ`
for every bounded measurable set `Ω ⊆ closedBall 0 R`. -/
private lemma differentiable_complexCircleProfile {d : ℕ} {Ω : Set (Rd d)} {R k : ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Ω ⊆ closedBall (0 : Rd d) R)
    {e₁ e₂ : Rd d} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ x in Ω, Complex.exp (Complex.I * (k : ℂ) *
        (Complex.cos z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ) +
          Complex.sin z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)))) := by
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  have hΩ_fin : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono hΩ_bdd) measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let F : ℂ → Rd d → ℂ := fun z x =>
    Complex.exp (Complex.I * (k : ℂ) *
      (Complex.cos z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ) + Complex.sin z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)))
  let F' : ℂ → Rd d → ℂ := fun z x =>
    Complex.I * (k : ℂ) *
      (-Complex.sin z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ) + Complex.cos z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)) * F z x
  have hcont_F : ∀ z : ℂ, Continuous (F z) := fun z => by
    dsimp only [F]
    have h1 : Continuous (fun x : Rd d => ((⟪x, e₁⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
    have h2 : Continuous (fun x : Rd d => ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
    exact Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul h1).add (continuous_const.mul h2)))
  have hcont_F' : ∀ z : ℂ, Continuous (F' z) := fun z => by
    dsimp only [F']
    have h1 : Continuous (fun x : Rd d => ((⟪x, e₁⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
    have h2 : Continuous (fun x : Rd d => ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
    exact (continuous_const.mul ((continuous_const.mul h1).add (continuous_const.mul h2))).mul
      (hcont_F z)
  have hinner_le : ∀ x ∈ Ω, |⟪x, e₁⟫_ℝ| ≤ R' ∧ |⟪x, e₂⟫_ℝ| ≤ R' := fun x hx => by
    have hxb : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hΩ_bdd hx
    have hxb' : ‖x‖ ≤ R' := hxb.trans (le_max_left R 0)
    constructor
    · calc |⟪x, e₁⟫_ℝ| ≤ ‖x‖ * ‖e₁‖ := abs_real_inner_le_norm x e₁
        _ = ‖x‖ := by rw [he₁, mul_one]
        _ ≤ R' := hxb'
    · calc |⟪x, e₂⟫_ℝ| ≤ ‖x‖ * ‖e₂‖ := abs_real_inner_le_norm x e₂
        _ = ‖x‖ := by rw [he₂, mul_one]
        _ ≤ R' := hxb'
  have hF_bd : ∀ (H : ℝ) (z : ℂ), |z.im| ≤ H → ∀ x ∈ Ω,
      ‖F z x‖ ≤ Real.exp (|k| * (2 * R' * Real.exp H)) := fun H z hz x hx => by
    dsimp only [F]
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre_le : (Complex.I * (k : ℂ) *
        (Complex.cos z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ) + Complex.sin z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ))).re ≤
        ‖Complex.I * (k : ℂ) *
          (Complex.cos z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ) + Complex.sin z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ))‖ :=
      Complex.re_le_norm _
    refine hre_le.trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
    have hc : ‖Complex.cos z‖ ≤ Real.exp H :=
      (norm_cos_le_exp_abs_im z).trans (Real.exp_le_exp.mpr hz)
    have hs : ‖Complex.sin z‖ ≤ Real.exp H :=
      (norm_sin_le_exp_abs_im z).trans (Real.exp_le_exp.mpr hz)
    have hi := hinner_le x hx
    calc ‖Complex.cos z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ) + Complex.sin z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)‖
        ≤ ‖Complex.cos z‖ * |⟪x, e₁⟫_ℝ| + ‖Complex.sin z‖ * |⟪x, e₂⟫_ℝ| := by
          simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
            norm_add_le (Complex.cos z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ))
              (Complex.sin z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ))
      _ ≤ Real.exp H * R' + Real.exp H * R' :=
          add_le_add
            (mul_le_mul hc hi.1 (abs_nonneg _) (Real.exp_pos H).le)
            (mul_le_mul hs hi.2 (abs_nonneg _) (Real.exp_pos H).le)
      _ = 2 * R' * Real.exp H := by ring
  intro z₀
  set H : ℝ := |z₀.im| + 1
  set M₀ : ℝ := Real.exp (|k| * (2 * R' * Real.exp H))
  set M₁ : ℝ := (|k| * (2 * R' * Real.exp H)) * M₀
  have hmeas_F : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict Ω) :=
    Eventually.of_forall fun z => (hcont_F z).aestronglyMeasurable
  have hint_F : Integrable (F z₀) (volume.restrict Ω) := by
    refine (integrable_const M₀).mono' (hcont_F z₀).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hΩ_meas).mpr (Eventually.of_forall fun x hx => ?_)
    exact hF_bd H z₀ (by dsimp only [H]; linarith) x hx
  have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict Ω) :=
    (hcont_F' z₀).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict Ω), ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ M₁ := by
    refine (ae_restrict_iff' hΩ_meas).mpr (Eventually.of_forall fun x hx z hz => ?_)
    have hzim : |z.im| ≤ H := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
      have h2 : |z.im| - |z₀.im| ≤ |z.im - z₀.im| := abs_sub_abs_le_abs_sub z.im z₀.im
      dsimp only [H]; linarith
    have hc : ‖Complex.cos z‖ ≤ Real.exp H :=
      (norm_cos_le_exp_abs_im z).trans (Real.exp_le_exp.mpr hzim)
    have hs : ‖Complex.sin z‖ ≤ Real.exp H :=
      (norm_sin_le_exp_abs_im z).trans (Real.exp_le_exp.mpr hzim)
    have hi := hinner_le x hx
    dsimp only [F', M₁]
    rw [norm_mul]
    refine mul_le_mul ?_ (hF_bd H z hzim x hx) (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
    calc ‖-Complex.sin z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ) + Complex.cos z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)‖
        ≤ ‖Complex.sin z‖ * |⟪x, e₁⟫_ℝ| + ‖Complex.cos z‖ * |⟪x, e₂⟫_ℝ| := by
          simpa [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] using
            norm_add_le (-Complex.sin z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ))
              (Complex.cos z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ))
      _ ≤ Real.exp H * R' + Real.exp H * R' :=
          add_le_add
            (mul_le_mul hs hi.1 (abs_nonneg _) (Real.exp_pos H).le)
            (mul_le_mul hc hi.2 (abs_nonneg _) (Real.exp_pos H).le)
      _ = 2 * R' * Real.exp H := by ring
  have hbound_int : Integrable (fun _ : Rd d => M₁) (volume.restrict Ω) := integrable_const M₁
  have hdiff : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => F w x) (F' z x) z :=
    Eventually.of_forall fun x z _ => by
      have h1 : HasDerivAt (fun w : ℂ => Complex.cos w * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ))
          (-Complex.sin z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ)) z :=
        (Complex.hasDerivAt_cos z).mul_const _
      have h2 : HasDerivAt (fun w : ℂ => Complex.sin w * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ))
          (Complex.cos z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)) z :=
        (Complex.hasDerivAt_sin z).mul_const _
      have harg := (h1.add h2).const_mul (Complex.I * (k : ℂ))
      simpa [F, F', mul_comm] using harg.cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hmeas_F hint_F hmeas_F' hbound hbound_int hdiff).2.differentiableAt

/-- **Unconditional Complex-Variety Continuation of Schiffer Zero-Spheres (`∀ d : ℕ`):**
For EVERY bounded measurable set `Ω ⊆ closedBall (0 : Rd d) R` and EVERY `k > 0`, if
`HasSchifferZeroSphere Ω k` (i.e., `domainFourier Ω ζ = 0` on the real sphere `‖ζ‖ = k`), then
`domainFourierComplex Ω ξc = 0` for EVERY complex wavevector `ξc : ComplexVec d` on the complex
Helmholtz variety `cdotND ξc ξc = k²`! -/
theorem hasSchifferZeroSphere_implies_zero_variety_ND {d : ℕ} {Ω : Set (Rd d)} {R k : ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Ω ⊆ closedBall (0 : Rd d) R)
    (hzero : HasSchifferZeroSphere Ω k) {ξc : ComplexVec d}
    (hvar : cdotND ξc ξc = (k : ℂ) ^ 2) :
    domainFourierComplex Ω ξc = 0 := by
  have hk : 0 < k := hzero.1
  rw [cdotND_self] at hvar
  have hre_eq : ‖ξc.re‖ ^ 2 - ‖ξc.im‖ ^ 2 = k ^ 2 := by
    have h := congrArg Complex.re hvar
    simpa [sq, Complex.mul_re] using h
  have horth : ⟪ξc.re, ξc.im⟫_ℝ = 0 := by
    have h := congrArg Complex.im hvar
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, zero_add, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, sq, zero_mul, add_zero] at h
    linarith
  by_cases him0 : ξc.im = 0
  · have hre_norm : ‖-ξc.re‖ = k := by
      rw [norm_neg]
      rw [him0, norm_zero, zero_pow two_ne_zero, sub_zero] at hre_eq
      nlinarith [norm_nonneg ξc.re]
    have hξeq : ξc = ⟨-(-ξc.re), 0⟩ := by
      cases ξc; simp only [ComplexVec.mk.injEq, neg_neg, true_and]; exact him0
    rw [hξeq, domainFourierComplex_real_eq]
    exact hzero.2 (-ξc.re) hre_norm
  · have him_pos : 0 < ‖ξc.im‖ := norm_pos_iff.mpr him0
    have hre_sq : ‖ξc.re‖ ^ 2 = ‖ξc.im‖ ^ 2 + k ^ 2 := by linarith
    have hre_pos : 0 < ‖ξc.re‖ := by
      by_contra hle; push Not at hle
      have h0 : ‖ξc.re‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0] at hre_sq; nlinarith [sq_pos_of_pos hk]
    let e₁ : Rd d := (‖ξc.re‖⁻¹ : ℝ) • ξc.re
    let e₂ : Rd d := (‖ξc.im‖⁻¹ : ℝ) • ξc.im
    have he₁ : ‖e₁‖ = 1 := by
      dsimp only [e₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hre_pos),
        inv_mul_cancel₀ hre_pos.ne']
    have he₂ : ‖e₂‖ = 1 := by
      dsimp only [e₂]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr him_pos),
        inv_mul_cancel₀ him_pos.ne']
    have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
      dsimp only [e₁, e₂]
      rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
    let F : ℂ → ℂ := fun z =>
      ∫ x in Ω, Complex.exp (Complex.I * (k : ℂ) *
        (Complex.cos z * ((⟪x, e₁⟫_ℝ : ℝ) : ℂ) + Complex.sin z * ((⟪x, e₂⟫_ℝ : ℝ) : ℂ)))
    have hF_real0 : ∀ θ : ℝ, F (θ : ℂ) = 0 := fun θ => by
      let ζ : Rd d := (-k) • (Real.cos θ • e₁ + Real.sin θ • e₂)
      have hζ_norm : ‖ζ‖ = k := by
        have hunit : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ = 1 := by
          have hsq : ‖Real.cos θ • e₁ + Real.sin θ • e₂‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul (Real.cos θ) e₁, norm_smul (Real.sin θ) e₂,
              Real.norm_eq_abs, Real.norm_eq_abs, he₁, he₂, mul_one, mul_one, sq_abs, sq_abs,
              real_inner_smul_left, real_inner_smul_right, he₁₂]
            linarith [Real.cos_sq_add_sin_sq θ]
          nlinarith [norm_nonneg (Real.cos θ • e₁ + Real.sin θ • e₂)]
        dsimp only [ζ]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hk, hunit, mul_one]
      have hFeq : F (θ : ℂ) = domainFourier Ω ζ := by
        dsimp only [F, domainFourier]
        refine setIntegral_congr_fun hΩ_meas fun x _ => ?_
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        congr 1
        have hin : ⟪x, ζ⟫_ℝ = (-k) * (Real.cos θ * ⟪x, e₁⟫_ℝ + Real.sin θ * ⟪x, e₂⟫_ℝ) := by
          dsimp only [ζ]
          rw [real_inner_smul_right, inner_add_right, real_inner_smul_right x e₁,
            real_inner_smul_right x e₂]
        rw [hin]
        push_cast; ring
      rw [hFeq]
      exact hzero.2 ζ hζ_norm
    have hF_diff : Differentiable ℂ F :=
      differentiable_complexCircleProfile hΩ_meas hΩ_bdd he₁ he₂
    have hF_an : AnalyticOnNhd ℂ F Set.univ :=
      Complex.analyticOnNhd_univ_iff_differentiable.mpr hF_diff
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hV_open, h0V, hVU⟩ := hU
      obtain ⟨ε, hε_pos, hballV⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
      refine ⟨((ε / 2 : ℝ) : ℂ), hVU ⟨hballV ?_, ?_⟩, hF_real0 (ε / 2)⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hε_pos)]
        linarith
      · exact Complex.ofReal_ne_zero.mpr (half_pos hε_pos).ne'
    have hF_all0 := hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (0 : ℂ)) hfreq
    set t : ℝ := Real.arsinh (‖ξc.im‖ / k)
    have hcosh : Real.cosh t = ‖ξc.re‖ / k := by
      have hsq : Real.cosh t ^ 2 = (‖ξc.re‖ / k) ^ 2 := by
        have hcs := Real.cosh_sq_sub_sinh_sq t
        rw [show Real.sinh t = ‖ξc.im‖ / k from Real.sinh_arsinh _] at hcs
        have h1 : Real.cosh t ^ 2 = 1 + (‖ξc.im‖ / k) ^ 2 := by linarith
        rw [h1, div_pow, div_pow, hre_sq]
        field_simp [hk.ne']
        ring
      nlinarith [Real.cosh_pos t, div_pos hre_pos hk]
    have hsinh : Real.sinh t = ‖ξc.im‖ / k := Real.sinh_arsinh _
    have hcos_it : Complex.cos (Complex.I * (t : ℂ)) = ((‖ξc.re‖ / k : ℝ) : ℂ) := by
      rw [mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh, hcosh]
    have hsin_it : Complex.sin (Complex.I * (t : ℂ)) = Complex.I * ((‖ξc.im‖ / k : ℝ) : ℂ) := by
      rw [mul_comm Complex.I, Complex.sin_mul_I, ← Complex.ofReal_sinh, hsinh, mul_comm]
    have heval : F (Complex.I * (t : ℂ)) = domainFourierComplex Ω ξc := by
      dsimp only [F, domainFourierComplex]
      refine setIntegral_congr_fun hΩ_meas fun x _ => ?_
      rw [hcos_it, hsin_it]
      dsimp only [cgoPlaneWaveND, evalRND]
      congr 1
      have hre_in : ⟪x, e₁⟫_ℝ = ‖ξc.re‖⁻¹ * ⟪ξc.re, x⟫_ℝ := by
        dsimp only [e₁]; rw [real_inner_smul_right, real_inner_comm]
      have him_in : ⟪x, e₂⟫_ℝ = ‖ξc.im‖⁻¹ * ⟪ξc.im, x⟫_ℝ := by
        dsimp only [e₂]; rw [real_inner_smul_right, real_inner_comm]
      rw [hre_in, him_in]
      have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
      have hrc : (‖ξc.re‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre_pos.ne'
      have hic : (‖ξc.im‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him_pos.ne'
      push_cast
      field_simp [hkc, hrc, hic]
    rw [← heval]
    exact hF_all0 (Set.mem_univ _)

end ComplexVarietyContinuation

/-! ## Section 2: Unconditional 2D Corner Obstruction for Every Convex Angle `α ∈ (0, π)` -/

section CornerObstruction2D

/-- Linear shear map `T_α(y₀, y₁) = (y₀ + cos α · y₁, sin α · y₁)` mapping the positive quadrant
`ℝ₊²` onto the open convex sector of opening angle `α ∈ (0, π)`. -/
def wedgeCLM2D (α : ℝ) : R2 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 ![y 0 + Real.cos α * y 1, Real.sin α * y 1]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }

/-- Open infinite 2D wedge of opening angle `α`: `wedgeCLM2D α '' quadrant2D`. -/
def wedge2D (α : ℝ) : Set R2 := wedgeCLM2D α '' quadrant2D

/-- Open corner rhombus of side `δ` and opening angle `α`: `wedgeCLM2D α '' cornerSquare2D δ`. -/
def wedgeCorner2D (α δ : ℝ) : Set R2 := wedgeCLM2D α '' cornerSquare2D δ

/-- `Ω ⊂ ℝ²` has a protruding convex corner of opening angle `α ∈ (0, π)` and size `δ > 0` at
vertex `x₀` in orthogonal orientation `U`. -/
def HasConvexCorner2D (Ω : Set R2) (x₀ : R2) (U : R2 ≃ₗᵢ[ℝ] R2) (α δ : ℝ) : Prop :=
  0 < α ∧ α < Real.pi ∧ 0 < δ ∧
    ((fun y => x₀ + U y) '' wedgeCorner2D α δ) ⊆ Ω ∧
    Ω ⊆ ((fun y => x₀ + U y) '' wedge2D α)

lemma wedgeCLM2D_injective {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    Function.Injective (wedgeCLM2D α) := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  intro x y hxy
  have h0 : x 0 + Real.cos α * x 1 = y 0 + Real.cos α * y 1 := by
    have := congrArg (fun v : R2 => v 0) hxy
    simpa [wedgeCLM2D] using this
  have h1 : Real.sin α * x 1 = Real.sin α * y 1 := by
    have := congrArg (fun v : R2 => v 1) hxy
    simpa [wedgeCLM2D] using this
  have hx1 : x 1 = y 1 := mul_left_cancel₀ hsin.ne' h1
  have hx0 : x 0 = y 0 := by rw [hx1] at h0; linarith
  ext i; fin_cases i <;> assumption

lemma det_wedgeCLM2D (α : ℝ) :
    LinearMap.det (wedgeCLM2D α).toLinearMap = Real.sin α := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b (wedgeCLM2D α).toLinearMap 0 0 = 1 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM2D, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix b b (wedgeCLM2D α).toLinearMap 0 1 = Real.cos α := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM2D, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix b b (wedgeCLM2D α).toLinearMap 1 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM2D, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix b b (wedgeCLM2D α).toLinearMap 1 1 = Real.sin α := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM2D, EuclideanSpace.basisFun_apply]
  rw [h00, h01, h10, h11]; ring

/-- Complex Helmholtz wavevector adapted to the 2D wedge of opening angle `α`:
`ζ(α, k, τ) = √(τ² + k²) (-sin(α/2), cos(α/2)) + i τ (cos(α/2), sin(α/2))`. -/
def wedgeCgoVec2D (α k τ : ℝ) : ComplexVec 2 where
  re := Real.sqrt (τ ^ 2 + k ^ 2) • WithLp.toLp 2 ![-Real.sin (α / 2), Real.cos (α / 2)]
  im := τ • WithLp.toLp 2 ![Real.cos (α / 2), Real.sin (α / 2)]

lemma norm_wedgeCgoVec2D_im (α k : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖(wedgeCgoVec2D α k τ).im‖ = τ := by
  let μ : R2 := WithLp.toLp 2 ![Real.cos (α / 2), Real.sin (α / 2)]
  have hμ : ‖μ‖ = 1 := by
    have hsq : ‖μ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [μ, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.cos_sq_add_sin_sq (α / 2)
    nlinarith [norm_nonneg μ]
  change ‖τ • μ‖ = τ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, hμ, mul_one]

theorem cdotND_wedgeCgoVec2D_self (α k τ : ℝ) :
    cdotND (wedgeCgoVec2D α k τ) (wedgeCgoVec2D α k τ) = (k : ℂ) ^ 2 := by
  rw [cdotND_self]
  let ν : R2 := WithLp.toLp 2 ![-Real.sin (α / 2), Real.cos (α / 2)]
  let μ : R2 := WithLp.toLp 2 ![Real.cos (α / 2), Real.sin (α / 2)]
  have hν : ‖ν‖ = 1 := by
    have hsq : ‖ν‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [ν, Real.norm_eq_abs, sq_abs, neg_sq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.sin_sq_add_cos_sq (α / 2)
    nlinarith [norm_nonneg ν]
  have hμ : ‖μ‖ = 1 := by
    have hsq : ‖μ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [μ, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.cos_sq_add_sin_sq (α / 2)
    nlinarith [norm_nonneg μ]
  have horth : ⟪ν, μ⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ i : Fin 2, μ i * ν i = 0
    rw [Fin.sum_univ_two]
    simp only [μ, ν, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hre : ‖(wedgeCgoVec2D α k τ).re‖ ^ 2 = τ ^ 2 + k ^ 2 := by
    change ‖Real.sqrt (τ ^ 2 + k ^ 2) • ν‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
  have him : ‖(wedgeCgoVec2D α k τ).im‖ ^ 2 = τ ^ 2 := by
    change ‖τ • μ‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hμ, mul_one, sq_abs]
  have hri : ⟪(wedgeCgoVec2D α k τ).re, (wedgeCgoVec2D α k τ).im⟫_ℝ = 0 := by
    change ⟪Real.sqrt (τ ^ 2 + k ^ 2) • ν, τ • μ⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, horth]; ring
  rw [hre, him, hri]; push_cast; ring

private lemma wedgeCgoWave2D_comp_eq_prod (α k τ : ℝ) (y : R2) :
    cgoPlaneWaveND (wedgeCgoVec2D α k τ) (wedgeCLM2D α y) =
      ∏ j : Fin 2, Complex.exp
        ((![-((τ * Real.cos (α / 2) : ℝ) : ℂ) -
              Complex.I * ((Real.sqrt (τ ^ 2 + k ^ 2) * Real.sin (α / 2) : ℝ) : ℂ),
            -((τ * Real.cos (α / 2) : ℝ) : ℂ) +
              Complex.I * ((Real.sqrt (τ ^ 2 + k ^ 2) * Real.sin (α / 2) : ℝ) : ℂ)] j) *
          (y j : ℂ)) := by
  unfold cgoPlaneWaveND evalRND wedgeCgoVec2D wedgeCLM2D
  rw [Fin.prod_univ_two, ← Complex.exp_add]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change Complex.I *
      (((Real.sqrt (τ ^ 2 + k ^ 2) * ∑ i : Fin 2,
          (![y 0 + Real.cos α * y 1, Real.sin α * y 1] i) *
            (![-Real.sin (α / 2), Real.cos (α / 2)] i) : ℝ) : ℂ) +
        Complex.I * ((τ * ∑ i : Fin 2,
          (![y 0 + Real.cos α * y 1, Real.sin α * y 1] i) *
            (![Real.cos (α / 2), Real.sin (α / 2)] i) : ℝ) : ℂ)) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsin_sub : Real.sin α * Real.cos (α / 2) - Real.cos α * Real.sin (α / 2) =
      Real.sin (α / 2) := by
    rw [← Real.sin_sub, show α - α / 2 = α / 2 by ring]
  have hcos_sub : Real.cos α * Real.cos (α / 2) + Real.sin α * Real.sin (α / 2) =
      Real.cos (α / 2) := by
    rw [← Real.cos_sub, show α - α / 2 = α / 2 by ring]
  have hs1 : (y 0 + Real.cos α * y 1) * -Real.sin (α / 2) +
      Real.sin α * y 1 * Real.cos (α / 2) =
      -Real.sin (α / 2) * y 0 + Real.sin (α / 2) * y 1 := by
    linear_combination y 1 * hsin_sub
  have hs2 : (y 0 + Real.cos α * y 1) * Real.cos (α / 2) +
      Real.sin α * y 1 * Real.sin (α / 2) =
      Real.cos (α / 2) * y 0 + Real.cos (α / 2) * y 1 := by
    linear_combination y 1 * hcos_sub
  rw [hs1, hs2]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma norm_wedgeCgoWave2D_comp (α k τ : ℝ) (y : R2) :
    ‖cgoPlaneWaveND (wedgeCgoVec2D α k τ) (wedgeCLM2D α y)‖ =
      Real.exp (-(τ * Real.cos (α / 2)) * y 0) * Real.exp (-(τ * Real.cos (α / 2)) * y 1) := by
  rw [wedgeCgoWave2D_comp_eq_prod, Fin.prod_univ_two, norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.sub_re,
    Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private lemma integrableOn_quadrant2D_prod_real_aux {f : Fin 2 → ℝ → ℝ}
    (hf : ∀ j : Fin 2, IntegrableOn (f j) (Ioi 0) volume) :
    IntegrableOn (fun x : R2 => ∏ j : Fin 2, f j (x j)) quadrant2D volume := by
  let posQuad : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => Ioi (0 : ℝ)
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → R2) ⁻¹' quadrant2D = posQuad := by
    ext c; simp [quadrant2D, posQuad]
  have hmp := (PiLp.volume_preserving_toLp (Fin 2)).restrict_preimage measurableSet_quadrant2D
  rw [hpre] at hmp
  refine (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding).mp ?_
  change Integrable (fun c : Fin 2 → ℝ => ∏ j : Fin 2, f j (c j))
    ((volume : Measure (Fin 2 → ℝ)).restrict posQuad)
  have hpi : (volume : Measure (Fin 2 → ℝ)).restrict posQuad =
      Measure.pi fun _ : Fin 2 => (volume : Measure ℝ).restrict (Ioi 0) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin 2 => (volume : Measure ℝ)) (fun _ => Ioi 0)
  rw [hpi]
  exact Integrable.fintype_prod hf

private lemma integral_quadrant2D_wedgeCgoWave2D_comp {α k τ : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hτ : 0 < τ) :
    ∫ y in quadrant2D, cgoPlaneWaveND (wedgeCgoVec2D α k τ) (wedgeCLM2D α y) =
      ((1 / (τ ^ 2 + k ^ 2 * Real.sin (α / 2) ^ 2) : ℝ) : ℂ) := by
  have hcos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set β : ℝ := τ * Real.cos (α / 2)
  set γ : ℝ := Real.sqrt (τ ^ 2 + k ^ 2) * Real.sin (α / 2)
  have hβ : 0 < β := mul_pos hτ hcos
  let a : Fin 2 → ℂ := ![-(β : ℂ) - Complex.I * (γ : ℂ), -(β : ℂ) + Complex.I * (γ : ℂ)]
  have heq : ∫ y in quadrant2D, cgoPlaneWaveND (wedgeCgoVec2D α k τ) (wedgeCLM2D α y) =
      ∫ y in quadrant2D, ∏ j : Fin 2, Complex.exp (a j * (y j : ℂ)) :=
    setIntegral_congr_fun measurableSet_quadrant2D fun y _ => wedgeCgoWave2D_comp_eq_prod α k τ y
  rw [heq, integral_quadrant2D_prod (fun j t => Complex.exp (a j * (t : ℂ))), Fin.prod_univ_two]
  have h0 : ∫ t : ℝ in Ioi 0,
      Complex.exp ((-(β : ℂ) - Complex.I * (γ : ℂ)) * (t : ℂ)) =
      1 / ((β : ℂ) + Complex.I * (γ : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β : ℂ) + Complex.I * (γ : ℂ)) (by simpa using hβ)
    simpa [sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  have h1 : ∫ t : ℝ in Ioi 0,
      Complex.exp ((-(β : ℂ) + Complex.I * (γ : ℂ)) * (t : ℂ)) =
      1 / ((β : ℂ) - Complex.I * (γ : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β : ℂ) - Complex.I * (γ : ℂ)) (by simpa using hβ)
    simpa [sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, one_div_mul_one_div]
  have hsum : β ^ 2 + γ ^ 2 = τ ^ 2 + k ^ 2 * Real.sin (α / 2) ^ 2 := by
    dsimp only [β, γ]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
    linear_combination τ ^ 2 * Real.cos_sq_add_sin_sq (α / 2)
  have hmul : ((β : ℂ) + Complex.I * (γ : ℂ)) * ((β : ℂ) - Complex.I * (γ : ℂ)) =
      ((τ ^ 2 + k ^ 2 * Real.sin (α / 2) ^ 2 : ℝ) : ℂ) := by
    rw [← hsum]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [hmul]; push_cast; rfl

/-- **Exact Closed-Form 2D Sector CGO Laplace Integral (`∀ α ∈ (0, π), τ > 0`):**
$$\int_{x \in \mathrm{wedge2D}(\alpha)} e^{i \zeta(\alpha, k, \tau) \cdot x}\,dx
  = \frac{\sin\alpha}{\tau^2 + k^2 \sin^2(\alpha / 2)}.$$ -/
theorem integral_wedge2D_cgo {α k τ : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) (hτ : 0 < τ) :
    ∫ x in wedge2D α, cgoPlaneWaveND (wedgeCgoVec2D α k τ) x =
      ((Real.sin α / (τ ^ 2 + k ^ 2 * Real.sin (α / 2) ^ 2) : ℝ) : ℂ) := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  unfold wedge2D
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_quadrant2D
    (fun x _ => (wedgeCLM2D α).hasFDerivAt.hasFDerivWithinAt)
    (wedgeCLM2D_injective hα0 hαπ).injOn]
  simp_rw [det_wedgeCLM2D, abs_of_pos hsin, Complex.real_smul]
  rw [integral_const_mul, integral_quadrant2D_wedgeCgoWave2D_comp hα0 hαπ hτ]
  push_cast; ring

/-- **Explicit 2D Convex-Corner Complex-Variety Lower Bound (`∀ α ∈ (0, π)`):**
For EVERY measurable `Ω ⊂ ℝ²` with a protruding convex corner of angle `α ∈ (0, π)` and size
`δ > 0`, EVERY `k : ℝ`, and EVERY `τ ≥ max (max |k| 1) (8 / (δ * cos(α/2)³))`,
the rotated complex wavevector `ξc = mapComplexVecND U (wedgeCgoVec2D α k τ)` satisfies
`cdotND ξc ξc = k²` and
`exp(-τ ‖x₀‖) * (sin α / (4 τ²)) ≤ ‖domainFourierComplex Ω ξc‖`. -/
theorem convex_corner_domain_2D_complex_variety_lower_bound {Ω : Set R2} {x₀ : R2}
    {U : R2 ≃ₗᵢ[ℝ] R2} {α δ k τ : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hcorner : HasConvexCorner2D Ω x₀ U α δ)
    (hτ : max (max |k| 1) (8 / (δ * Real.cos (α / 2) ^ 3)) ≤ τ) :
    let ξc := mapComplexVecND U (wedgeCgoVec2D α k τ)
    cdotND ξc ξc = (k : ℂ) ^ 2 ∧
      Real.exp (-τ * ‖x₀‖) * (Real.sin α / (4 * τ ^ 2)) ≤ ‖domainFourierComplex Ω ξc‖ := by
  intro ξc
  obtain ⟨hα0, hαπ, hδ, hsub_in, hsub_out⟩ := hcorner
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hcos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hτ_k : |k| ≤ τ := (le_max_left _ _).trans ((le_max_left _ _).trans hτ)
  have hτ_1 : 1 ≤ τ := (le_max_right _ _).trans ((le_max_left _ _).trans hτ)
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_1
  have hτ_tail : 8 / (δ * Real.cos (α / 2) ^ 3) ≤ τ := (le_max_right _ _).trans hτ
  refine ⟨by rw [cdotND_mapComplexVecND_self, cdotND_wedgeCgoVec2D_self], ?_⟩
  let Ω₁ : Set R2 := (fun y => U.symm (y - x₀)) '' Ω
  have hΩ_eq : Ω = (fun y => x₀ + U y) '' Ω₁ := by
    ext x; constructor
    · intro hx; exact ⟨U.symm (x - x₀), ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
  have hΩ₁_meas : MeasurableSet Ω₁ := by
    let e : R2 ≃ᵐ R2 := (MeasurableEquiv.subRight x₀).trans U.symm.toHomeomorph.toMeasurableEquiv
    exact e.measurableEmbedding.measurableSet_image.mpr hΩ_meas
  have hΩ₁_in : wedgeCorner2D α δ ⊆ Ω₁ := fun y hy =>
    ⟨x₀ + U y, hsub_in ⟨y, hy, rfl⟩, by simp⟩
  have hΩ₁_out : Ω₁ ⊆ wedge2D α := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsub_out hx
    simpa using hy
  -- Pull `Ω₁` back through `wedgeCLM2D α` to `Ω₂ ⊆ quadrant2D`:
  let Ω₂ : Set R2 := quadrant2D ∩ (wedgeCLM2D α) ⁻¹' Ω₁
  have hΩ₂_meas : MeasurableSet Ω₂ :=
    measurableSet_quadrant2D.inter ((wedgeCLM2D α).continuous.measurable hΩ₁_meas)
  have hΩ₁_img : wedgeCLM2D α '' Ω₂ = Ω₁ := by
    ext x; constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, hyq, rfl⟩ := hΩ₁_out hx
      exact ⟨y, ⟨hyq, hx⟩, rfl⟩
  have hΩ₂_in : cornerSquare2D δ ⊆ Ω₂ := fun y hy =>
    ⟨cornerSquare2D_subset_quadrant2D δ hy, hΩ₁_in ⟨y, hy, rfl⟩⟩
  have hΩ₂_out : Ω₂ ⊆ quadrant2D := Set.inter_subset_left
  let w : R2 → ℂ := fun y => cgoPlaneWaveND (wedgeCgoVec2D α k τ) (wedgeCLM2D α y)
  set β : ℝ := τ * Real.cos (α / 2)
  have hβ : 0 < β := mul_pos hτ_pos hcos
  have hw_cont : Continuous w :=
    (contDiff_cgoPlaneWaveND (wedgeCgoVec2D α k τ)).continuous.comp (wedgeCLM2D α).continuous
  have hnw_int : IntegrableOn (fun y => ‖w y‖) quadrant2D volume := by
    have hfun : (fun y : R2 => ‖w y‖) = fun y => ∏ j : Fin 2, Real.exp (-β * y j) := by
      ext y; rw [norm_wedgeCgoWave2D_comp, Fin.prod_univ_two]
    rw [hfun]
    exact integrableOn_quadrant2D_prod_real_aux fun _ => integrableOn_exp_mul_Ioi (by linarith) 0
  have hw_int : IntegrableOn w quadrant2D volume :=
    (integrable_norm_iff hw_cont.aestronglyMeasurable).mp hnw_int
  -- Split `∫_{quadrant2D} w = ∫_{Ω₂} w + ∫_{quadrant2D \ Ω₂} w`:
  have hsplit : ∫ y in Ω₂, w y = (∫ y in quadrant2D, w y) - ∫ y in quadrant2D \ Ω₂, w y := by
    have hdisj : Disjoint Ω₂ (quadrant2D \ Ω₂) := disjoint_sdiff_self_right
    have hunion : Ω₂ ∪ (quadrant2D \ Ω₂) = quadrant2D := Set.union_sdiff_cancel hΩ₂_out
    have hu := setIntegral_union hdisj (measurableSet_quadrant2D.diff hΩ₂_meas)
      (hw_int.mono_set hΩ₂_out) (hw_int.mono_set Set.sdiff_subset)
    rw [hunion] at hu
    linear_combination -hu
  -- Main term lower bound `1 / (2 τ²) ≤ ‖∫_{quadrant2D} w‖`:
  have hmain_ge : 1 / (2 * τ ^ 2) ≤ ‖∫ y in quadrant2D, w y‖ := by
    rw [integral_quadrant2D_wedgeCgoWave2D_comp hα0 hαπ hτ_pos, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (τ ^ 2 + k ^ 2 * Real.sin (α / 2) ^ 2))]
    have hsin_le : Real.sin (α / 2) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (α / 2)
      nlinarith [sq_nonneg (Real.cos (α / 2))]
    have hk_sq : k ^ 2 ≤ τ ^ 2 := by
      rw [← sq_abs k]; exact pow_le_pow_left₀ (abs_nonneg k) hτ_k 2
    have hden : τ ^ 2 + k ^ 2 * Real.sin (α / 2) ^ 2 ≤ 2 * τ ^ 2 := by
      nlinarith [sq_nonneg k]
    exact one_div_le_one_div_of_le (by positivity) hden
  -- Tail upper bound `‖∫_{quadrant2D \ Ω₂} w‖ ≤ 2 / (δ * β³) ≤ 1 / (4 * τ²)`:
  have hlin0_int : IntegrableOn (fun y : R2 => y 0 * ‖w y‖) quadrant2D volume := by
    have hfun : (fun y : R2 => y 0 * ‖w y‖) =
        fun y => ∏ j : Fin 2,
          (![fun t => t * Real.exp (-β * t), fun t => Real.exp (-β * t)] j) (y j) := by
      ext y; rw [norm_wedgeCgoWave2D_comp, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hfun]
    refine integrableOn_quadrant2D_prod_real_aux fun j => ?_
    fin_cases j
    · exact integrableOn_Ioi_mul_exp_neg_mul hβ
    · exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0
  have hlin1_int : IntegrableOn (fun y : R2 => y 1 * ‖w y‖) quadrant2D volume := by
    have hfun : (fun y : R2 => y 1 * ‖w y‖) =
        fun y => ∏ j : Fin 2,
          (![fun t => Real.exp (-β * t), fun t => t * Real.exp (-β * t)] j) (y j) := by
      ext y; rw [norm_wedgeCgoWave2D_comp, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hfun]
    refine integrableOn_quadrant2D_prod_real_aux fun j => ?_
    fin_cases j
    · exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0
    · exact integrableOn_Ioi_mul_exp_neg_mul hβ
  have hlin0_eq : ∫ y in quadrant2D, y 0 * ‖w y‖ = 1 / β ^ 3 := by
    have hfun : (fun y : R2 => y 0 * ‖w y‖) =
        fun y => ∏ j : Fin 2,
          (![fun t => t * Real.exp (-β * t), fun t => Real.exp (-β * t)] j) (y j) := by
      ext y; rw [norm_wedgeCgoWave2D_comp, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hfun, integral_quadrant2D_prod_real, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, integral_Ioi_mul_exp_neg_mul hβ,
      integral_Ioi_exp_neg_mul hβ]
    ring
  have hlin1_eq : ∫ y in quadrant2D, y 1 * ‖w y‖ = 1 / β ^ 3 := by
    have hfun : (fun y : R2 => y 1 * ‖w y‖) =
        fun y => ∏ j : Fin 2,
          (![fun t => Real.exp (-β * t), fun t => t * Real.exp (-β * t)] j) (y j) := by
      ext y; rw [norm_wedgeCgoWave2D_comp, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hfun, integral_quadrant2D_prod_real, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, integral_Ioi_mul_exp_neg_mul hβ,
      integral_Ioi_exp_neg_mul hβ]
    ring
  have hsum_int : IntegrableOn (fun y : R2 => (1 / δ) * (y 0 * ‖w y‖ + y 1 * ‖w y‖))
      quadrant2D volume :=
    Integrable.const_mul (hlin0_int.add hlin1_int) (1 / δ)
  have htail_le : ‖∫ y in quadrant2D \ Ω₂, w y‖ ≤ 1 / (4 * τ ^ 2) := by
    have hsub_sdiff : quadrant2D \ Ω₂ ⊆ quadrant2D \ cornerSquare2D δ :=
      Set.sdiff_subset_sdiff_right hΩ₂_in
    have h1 : ‖∫ y in quadrant2D \ Ω₂, w y‖ ≤ ∫ y in quadrant2D \ Ω₂, ‖w y‖ :=
      norm_integral_le_integral_norm w
    have h2 : ∫ y in quadrant2D \ Ω₂, ‖w y‖ ≤ ∫ y in quadrant2D \ cornerSquare2D δ, ‖w y‖ :=
      setIntegral_mono_set (hnw_int.mono_set Set.sdiff_subset)
        (ae_of_all _ fun y => norm_nonneg (w y)) (Eventually.of_forall hsub_sdiff)
    have h3 : ∫ y in quadrant2D \ cornerSquare2D δ, ‖w y‖ ≤
        ∫ y in quadrant2D \ cornerSquare2D δ, (1 / δ) * (y 0 * ‖w y‖ + y 1 * ‖w y‖) := by
      refine setIntegral_mono_on (hnw_int.mono_set Set.sdiff_subset)
        (hsum_int.mono_set Set.sdiff_subset)
        (measurableSet_quadrant2D.diff (measurableSet_cornerSquare2D δ)) fun y hy => ?_
      have hy0 : 0 < y 0 := hy.1 0
      have hy1 : 0 < y 1 := hy.1 1
      have hge : δ ≤ y 0 + y 1 := by
        by_contra hlt; push Not at hlt
        have h0lt : y 0 < δ := by linarith
        have h1lt : y 1 < δ := by linarith
        exact hy.2 fun j => by
          fin_cases j
          · exact ⟨hy0, h0lt⟩
          · exact ⟨hy1, h1lt⟩
      have hratio : 1 ≤ (1 / δ) * (y 0 + y 1) := by
        rw [one_div_mul_eq_div, one_le_div hδ]; exact hge
      calc ‖w y‖ = 1 * ‖w y‖ := (one_mul _).symm
        _ ≤ ((1 / δ) * (y 0 + y 1)) * ‖w y‖ :=
            mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
        _ = (1 / δ) * (y 0 * ‖w y‖ + y 1 * ‖w y‖) := by ring
    have h4 : ∫ y in quadrant2D \ cornerSquare2D δ, (1 / δ) * (y 0 * ‖w y‖ + y 1 * ‖w y‖) ≤
        ∫ y in quadrant2D, (1 / δ) * (y 0 * ‖w y‖ + y 1 * ‖w y‖) := by
      refine setIntegral_mono_set hsum_int ?_ (Eventually.of_forall Set.sdiff_subset)
      refine (ae_restrict_iff' measurableSet_quadrant2D).mpr (Eventually.of_forall fun y hy => ?_)
      have hy0 : 0 < y 0 := hy 0
      have hy1 : 0 < y 1 := hy 1
      positivity
    have h5 : ∫ y in quadrant2D, (1 / δ) * (y 0 * ‖w y‖ + y 1 * ‖w y‖) = 2 / (δ * β ^ 3) := by
      rw [integral_const_mul, integral_add hlin0_int hlin1_int, hlin0_eq, hlin1_eq]
      ring
    have h6 : 2 / (δ * β ^ 3) ≤ 1 / (4 * τ ^ 2) := by
      have hmul_le : 8 ≤ τ * (δ * Real.cos (α / 2) ^ 3) := (div_le_iff₀ (by positivity)).mp hτ_tail
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp only [β]
      have hpow : (τ * Real.cos (α / 2)) ^ 3 = τ ^ 3 * Real.cos (α / 2) ^ 3 := mul_pow _ _ _
      rw [hpow]
      nlinarith [pow_pos hτ_pos 2]
    linarith
  have hΩ₂_ge : 1 / (4 * τ ^ 2) ≤ ‖∫ y in Ω₂, w y‖ := by
    have hrev := norm_sub_norm_le (∫ y in quadrant2D, w y) (∫ y in quadrant2D \ Ω₂, w y)
    have hq : 1 / (2 * τ ^ 2) - 1 / (4 * τ ^ 2) = 1 / (4 * τ ^ 2) := by ring
    rw [hsplit]; linarith
  -- Push back through `wedgeCLM2D α` and the rigid motion `(x₀, U)`:
  have hΩ₁_norm : ‖domainFourierComplex Ω₁ (wedgeCgoVec2D α k τ)‖ =
      Real.sin α * ‖∫ y in Ω₂, w y‖ := by
    unfold domainFourierComplex
    rw [← hΩ₁_img, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩ₂_meas
      (fun x _ => (wedgeCLM2D α).hasFDerivAt.hasFDerivWithinAt)
      (wedgeCLM2D_injective hα0 hαπ).injOn]
    simp_rw [det_wedgeCLM2D, abs_of_pos hsin, Complex.real_smul]
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin]
  have hΩ_norm : ‖domainFourierComplex Ω ξc‖ =
      Real.exp (-⟪ξc.im, x₀⟫_ℝ) * ‖domainFourierComplex Ω₁ (wedgeCgoVec2D α k τ)‖ := by
    conv_lhs => rw [hΩ_eq]
    rw [domainFourierComplex_rigidMotion]
    have hmap : mapComplexVecND U.symm ξc = wedgeCgoVec2D α k τ := by
      simp [ξc, mapComplexVecND]
    rw [hmap, norm_mul, Complex.norm_exp]
    congr 2
    simp [evalRND, mul_add, mul_left_comm Complex.I]
  have hexp_ge : Real.exp (-τ * ‖x₀‖) ≤ Real.exp (-⟪ξc.im, x₀⟫_ℝ) := by
    refine Real.exp_le_exp.mpr ?_
    have hcs : |⟪ξc.im, x₀⟫_ℝ| ≤ ‖ξc.im‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
    have him : ‖ξc.im‖ = τ := by
      dsimp only [ξc, mapComplexVecND]
      rw [U.norm_map, norm_wedgeCgoVec2D_im α k hτ_pos.le]
    rw [him] at hcs
    linarith [(abs_le.mp hcs).2]
  rw [hΩ_norm, hΩ₁_norm]
  calc Real.exp (-τ * ‖x₀‖) * (Real.sin α / (4 * τ ^ 2))
      = Real.exp (-τ * ‖x₀‖) * (Real.sin α * (1 / (4 * τ ^ 2))) := by ring
    _ ≤ Real.exp (-⟪ξc.im, x₀⟫_ℝ) * (Real.sin α * ‖∫ y in Ω₂, w y‖) :=
        mul_le_mul hexp_ge (mul_le_mul_of_nonneg_left hΩ₂_ge hsin.le)
          (by positivity) (Real.exp_pos _).le

/-- **Unconditional 2D Williams (1976) Corner Obstruction (`∀ α ∈ (0, π), k > 0`):**
NO bounded measurable domain `Ω ⊂ ℝ²` with a protruding convex corner of ANY angle `α ∈ (0, π)`
can have ANY Schiffer zero-sphere `HasSchifferZeroSphere Ω k`! -/
theorem convex_corner_domain_2D_no_schiffer_zero_sphere {Ω : Set R2} {R : ℝ} {x₀ : R2}
    {U : R2 ≃ₗᵢ[ℝ] R2} {α δ k : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Ω ⊆ closedBall (0 : R2) R) (hcorner : HasConvexCorner2D Ω x₀ U α δ) :
    ¬ HasSchifferZeroSphere Ω k := by
  intro hzero
  set τ : ℝ := max (max |k| 1) (8 / (δ * Real.cos (α / 2) ^ 3))
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hvar, hlb⟩ :=
    convex_corner_domain_2D_complex_variety_lower_bound hΩ_meas hcorner (le_refl τ)
  have h0 := hasSchifferZeroSphere_implies_zero_variety_ND hΩ_meas hΩ_bdd hzero hvar
  rw [h0, norm_zero] at hlb
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hcorner.1 hcorner.2.1
  have hpos : 0 < Real.exp (-τ * ‖x₀‖) * (Real.sin α / (4 * τ ^ 2)) := by positivity
  linarith

/-- Explicit concrete non-box 2D witness: open equilateral triangle of side length `1` with
corner angle `α = π / 3` at the origin. -/
def equilateralTriangle2D : Set R2 :=
  {x : R2 | 0 < x 1 ∧ x 1 < Real.sqrt 3 * x 0 ∧ Real.sqrt 3 * x 0 + x 1 < Real.sqrt 3}

/-- **Concrete Non-Box 2D Witness (`α = π / 3`):**
The equilateral triangle `equilateralTriangle2D` has NO Schiffer zero-sphere for ANY `k > 0`! -/
theorem equilateralTriangle2D_no_schiffer_zero_sphere {k : ℝ} :
    ¬ HasSchifferZeroSphere equilateralTriangle2D k := by
  have hmeas : MeasurableSet equilateralTriangle2D := by
    have heq : equilateralTriangle2D =
        {x : R2 | 0 < x 1} ∩ ({x : R2 | x 1 < Real.sqrt 3 * x 0} ∩
          {x : R2 | Real.sqrt 3 * x 0 + x 1 < Real.sqrt 3}) := by
      ext x; simp [equilateralTriangle2D]
    rw [heq]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj 1).continuous
        (continuous_const.mul (EuclideanSpace.proj 0).continuous)).measurableSet.inter
        (isOpen_lt ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
          (EuclideanSpace.proj 1).continuous) continuous_const).measurableSet)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hbdd : equilateralTriangle2D ⊆ closedBall (0 : R2) 2 := by
    intro x ⟨hx1, hx2, hx3⟩
    rw [mem_closedBall, dist_zero_right]
    have hx0_pos : 0 < x 0 := by nlinarith
    have hx0_lt : x 0 < 1 := by nlinarith
    have hx1_lt : x 1 < Real.sqrt 3 := by nlinarith
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h1 : x 0 ^ 2 ≤ 1 := by nlinarith
      have h2 : x 1 ^ 2 ≤ 3 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        nlinarith
      linarith
    nlinarith [norm_nonneg x]
  have hcorner : HasConvexCorner2D equilateralTriangle2D 0 (LinearIsometryEquiv.refl ℝ R2)
      (Real.pi / 3) (1 / 2) := by
    refine ⟨by positivity, by linarith [Real.pi_pos], by norm_num, ?_, ?_⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy0 := hy 0; have hy1 := hy 1
      have hs3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      change (0 : R2) + wedgeCLM2D (Real.pi / 3) y ∈ equilateralTriangle2D
      rw [zero_add]
      have hc0 : wedgeCLM2D (Real.pi / 3) y 0 = y 0 + (1 / 2) * y 1 := by
        simp [wedgeCLM2D, Real.cos_pi_div_three]
      have hc1 : wedgeCLM2D (Real.pi / 3) y 1 = (Real.sqrt 3 / 2) * y 1 := by
        simp [wedgeCLM2D, Real.sin_pi_div_three]
      refine ⟨?_, ?_, ?_⟩
      · rw [hc1]; nlinarith
      · rw [hc0, hc1]; nlinarith
      · rw [hc0, hc1]; nlinarith
    · intro x ⟨hx1, hx2, hx3⟩
      refine ⟨x, ?_, by simp⟩
      let y : R2 := WithLp.toLp 2 ![x 0 - x 1 / Real.sqrt 3, 2 * x 1 / Real.sqrt 3]
      have hy0 : y 0 = x 0 - x 1 / Real.sqrt 3 := rfl
      have hy1 : y 1 = 2 * x 1 / Real.sqrt 3 := rfl
      refine ⟨y, ?_, ?_⟩
      · intro j; fin_cases j
        · change 0 < y 0; rw [hy0, sub_pos, div_lt_iff₀ hs3]; linarith
        · change 0 < y 1; rw [hy1]; positivity
      · ext i; fin_cases i
        · change y 0 + Real.cos (Real.pi / 3) * y 1 = x 0
          rw [hy0, hy1, Real.cos_pi_div_three]; ring
        · change Real.sin (Real.pi / 3) * y 1 = x 1
          rw [hy1, Real.sin_pi_div_three]; field_simp [hs3.ne']
  exact convex_corner_domain_2D_no_schiffer_zero_sphere hmeas hbdd hcorner

end CornerObstruction2D

/-! ## Section 3: Unconditional 3D Corner Obstruction (Right & Arbitrary Dihedral Corners) -/

section CornerObstruction3D

/-- `Ω ⊂ ℝ³` has a right-angled protruding octant corner of size `δ > 0` at `x₀` in orientation
`U`: `shiftedCornerCube x₀ U δ ⊆ Ω ⊆ shiftedOctant3D x₀ U`. -/
def HasRightCorner3D (Ω : Set R3) (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (δ : ℝ) : Prop :=
  0 < δ ∧ shiftedCornerCube x₀ U δ ⊆ Ω ∧ Ω ⊆ shiftedOctant3D x₀ U

/-- **Explicit 3D Right-Corner Complex-Variety Lower Bound (via `ExplicitCornerScattering3D`):**
For EVERY measurable `Ω ⊂ ℝ³` with `HasRightCorner3D Ω x₀ U δ`, EVERY `k : ℝ`, and EVERY
`τ ≥ cornerTau0 k δ 1 0 1`, `ξc = mapComplexVec3D U (cornerCgoVec k τ)` satisfies
`cdotND ξc ξc = k²` and `exp(-τ ‖x₀‖) / (2 τ³) ≤ ‖domainFourierComplex Ω ξc‖`. -/
theorem right_corner_domain_3D_complex_variety_lower_bound {Ω : Set R3} {x₀ : R3}
    {U : R3 ≃ₗᵢ[ℝ] R3} {δ k τ : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hcorner : HasRightCorner3D Ω x₀ U δ) (hτ : cornerTau0 k δ 1 0 1 ≤ τ) :
    let ξc := mapComplexVec3D U (cornerCgoVec k τ)
    cdotND ξc ξc = (k : ℂ) ^ 2 ∧
      Real.exp (-τ * ‖x₀‖) * (1 / (2 * τ ^ 3)) ≤ ‖domainFourierComplex Ω ξc‖ := by
  intro ξc
  obtain ⟨hδ, hsub_in, hsub_out⟩ := hcorner
  have hτ_pos : 0 < τ :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (cornerTau0_ge_one k δ 1 0 1)) hτ
  refine ⟨by rw [cdotND_mapComplexVec3D_self, cdotND_cornerCgoVec_self], ?_⟩
  let f : R3 → ℂ := Ω.indicator (fun _ => (1 : ℂ))
  have hmeas_f : AEStronglyMeasurable f volume :=
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : R3 => (1 : ℂ)) volume).indicator
      hΩ_meas
  have hlip : ∀ x ∈ shiftedCornerCube x₀ U δ, ‖f x - 1‖ ≤ 0 * ‖x - x₀‖ := fun x hx => by
    simp [f, Set.indicator_of_mem (hsub_in hx)]
  have hbdd : ∀ x ∈ shiftedOctant3D x₀ U, ‖f x‖ ≤ 1 := fun x _ => by
    by_cases hx : x ∈ Ω <;> simp [f, hx]
  have hlb := norm_integral_shiftedCorner_cgo_lower_bound x₀ U hδ zero_lt_one (by simp)
    le_rfl zero_le_one hmeas_f hlip hbdd hτ
  simp only [norm_one] at hlb
  have hint_eq : ∫ x in shiftedOctant3D x₀ U, f x * shiftedCornerCgoWave x₀ U k τ x =
      Complex.exp (-Complex.I * evalRND ξc x₀) * domainFourierComplex Ω ξc := by
    have h1 : ∫ x in shiftedOctant3D x₀ U, f x * shiftedCornerCgoWave x₀ U k τ x =
        ∫ x in Ω, shiftedCornerCgoWave x₀ U k τ x := by
      have hind : (fun x => f x * shiftedCornerCgoWave x₀ U k τ x) =
          Ω.indicator (shiftedCornerCgoWave x₀ U k τ) := by
        ext x; by_cases hx : x ∈ Ω <;> simp [f, hx]
      rw [hind, setIntegral_indicator hΩ_meas, Set.inter_eq_right.mpr hsub_out]
    rw [h1]
    unfold domainFourierComplex
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ_meas fun x _ => ?_
    exact shiftedCornerCgoWave_eq_mul_cgoPlaneWave x₀ U k τ x
  rw [hint_eq, norm_mul, Complex.norm_exp] at hlb
  have hre : (-Complex.I * evalRND ξc x₀).re = ⟪ξc.im, x₀⟫_ℝ := by
    simp [evalRND, mul_add, mul_left_comm Complex.I]
  rw [hre] at hlb
  have hnorm_im : ‖ξc.im‖ = τ := by
    dsimp only [ξc, mapComplexVec3D, cornerCgoVec]
    rw [U.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos, norm_cornerMu, mul_one]
  have hle_exp : Real.exp ⟪ξc.im, x₀⟫_ℝ ≤ Real.exp (τ * ‖x₀‖) := by
    refine Real.exp_le_exp.mpr ?_
    have hcs := abs_real_inner_le_norm ξc.im x₀
    rw [hnorm_im] at hcs
    exact (le_abs_self _).trans hcs
  have h1 : 1 / (2 * τ ^ 3) ≤ Real.exp (τ * ‖x₀‖) * ‖domainFourierComplex Ω ξc‖ :=
    hlb.trans (mul_le_mul_of_nonneg_right hle_exp (norm_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-τ * ‖x₀‖)).le
  have hcancel : Real.exp (-τ * ‖x₀‖) * (Real.exp (τ * ‖x₀‖) * ‖domainFourierComplex Ω ξc‖) =
      ‖domainFourierComplex Ω ξc‖ := by
    rw [← mul_assoc, ← Real.exp_add, show -τ * ‖x₀‖ + τ * ‖x₀‖ = 0 by ring, Real.exp_zero, one_mul]
  linarith

/-- **Unconditional 3D Williams Right-Corner Obstruction (`∀ k > 0`):**
NO bounded measurable 3D domain `Ω ⊂ ℝ³` with a protruding right-angled corner can have ANY
Schiffer zero-sphere `HasSchifferZeroSphere Ω k`! -/
theorem right_corner_domain_3D_no_schiffer_zero_sphere {Ω : Set R3} {R : ℝ} {x₀ : R3}
    {U : R3 ≃ₗᵢ[ℝ] R3} {δ k : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Ω ⊆ closedBall (0 : R3) R) (hcorner : HasRightCorner3D Ω x₀ U δ) :
    ¬ HasSchifferZeroSphere Ω k := by
  intro hzero
  set τ : ℝ := cornerTau0 k δ 1 0 1
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one (cornerTau0_ge_one k δ 1 0 1)
  obtain ⟨hvar, hlb⟩ :=
    right_corner_domain_3D_complex_variety_lower_bound hΩ_meas hcorner (le_refl τ)
  have h0 := hasSchifferZeroSphere_implies_zero_variety_ND hΩ_meas hΩ_bdd hzero hvar
  rw [h0, norm_zero] at hlb
  have hpos : 0 < Real.exp (-τ * ‖x₀‖) * (1 / (2 * τ ^ 3)) := by positivity
  linarith

/-- Linear shear map `T_α(y₀, y₁, y₂) = (y₀ + cos α · y₁, sin α · y₁, y₂)` mapping the positive
octant `ℝ₊³` onto the open 3D prismatic wedge of dihedral angle `α ∈ (0, π)`. -/
def wedgeCLM3D (α : ℝ) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 ![y 0 + Real.cos α * y 1, Real.sin α * y 1, y 2]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }

/-- Open infinite 3D prismatic wedge of dihedral angle `α`: `wedgeCLM3D α '' octant3D`. -/
def wedge3D (α : ℝ) : Set R3 := wedgeCLM3D α '' octant3D

/-- Open 3D corner prism of side `δ` and dihedral angle `α`: `wedgeCLM3D α '' cornerCube δ`. -/
def wedgeCorner3D (α δ : ℝ) : Set R3 := wedgeCLM3D α '' cornerCube δ

/-- `Ω ⊂ ℝ³` has a protruding prismatic corner of arbitrary dihedral angle `α ∈ (0, π)` and size
`δ > 0` at vertex `x₀` in orthogonal orientation `U`. -/
def HasDihedralCorner3D (Ω : Set R3) (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (α δ : ℝ) : Prop :=
  0 < α ∧ α < Real.pi ∧ 0 < δ ∧
    ((fun y => x₀ + U y) '' wedgeCorner3D α δ) ⊆ Ω ∧
    Ω ⊆ ((fun y => x₀ + U y) '' wedge3D α)

lemma wedgeCLM3D_injective {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    Function.Injective (wedgeCLM3D α) := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  intro x y hxy
  have h0 : x 0 + Real.cos α * x 1 = y 0 + Real.cos α * y 1 := by
    have := congrArg (fun v : R3 => v 0) hxy
    simpa [wedgeCLM3D] using this
  have h1 : Real.sin α * x 1 = Real.sin α * y 1 := by
    have := congrArg (fun v : R3 => v 1) hxy
    simpa [wedgeCLM3D] using this
  have h2 : x 2 = y 2 := by
    have := congrArg (fun v : R3 => v 2) hxy
    simpa [wedgeCLM3D] using this
  have hx1 : x 1 = y 1 := mul_left_cancel₀ hsin.ne' h1
  have hx0 : x 0 = y 0 := by rw [hx1] at h0; linarith
  ext i; fin_cases i <;> assumption

lemma det_wedgeCLM3D (α : ℝ) :
    LinearMap.det (wedgeCLM3D α).toLinearMap = Real.sin α := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have h00 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 0 0 = 1 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 0 1 = Real.cos α := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  have h02 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 0 2 = 0 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 1 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 1 1 = Real.sin α := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  have h12 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 1 2 = 0 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  have h20 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 2 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  have h21 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 2 1 = 0 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  have h22 : LinearMap.toMatrix b b (wedgeCLM3D α).toLinearMap 2 2 = 1 := by
    simp [b, LinearMap.toMatrix_apply, wedgeCLM3D, EuclideanSpace.basisFun_apply]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]; ring

/-- Complex Helmholtz wavevector adapted to the 3D prismatic wedge of dihedral angle `α`:
`ζ(α, k, τ) = √(τ² + k²) (-sin(α/2), cos(α/2), 0)
            + i τ (√(2/3) cos(α/2), √(2/3) sin(α/2), 1/√3)`. -/
def wedgeCgoVec3D (α k τ : ℝ) : ComplexVec 3 where
  re := Real.sqrt (τ ^ 2 + k ^ 2) • WithLp.toLp 2 ![-Real.sin (α / 2), Real.cos (α / 2), 0]
  im := τ • WithLp.toLp 2
    ![Real.sqrt (2 / 3) * Real.cos (α / 2), Real.sqrt (2 / 3) * Real.sin (α / 2), 1 / Real.sqrt 3]

lemma norm_wedgeCgoVec3D_im (α k : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖(wedgeCgoVec3D α k τ).im‖ = τ := by
  let μ : R3 := WithLp.toLp 2
    ![Real.sqrt (2 / 3) * Real.cos (α / 2), Real.sqrt (2 / 3) * Real.sin (α / 2), 1 / Real.sqrt 3]
  have hμ : ‖μ‖ = 1 := by
    have hsq : ‖μ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [μ, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linear_combination (2 / 3 : ℝ) * Real.cos_sq_add_sin_sq (α / 2)
    nlinarith [norm_nonneg μ]
  change ‖τ • μ‖ = τ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, hμ, mul_one]

theorem cdotND_wedgeCgoVec3D_self (α k τ : ℝ) :
    cdotND (wedgeCgoVec3D α k τ) (wedgeCgoVec3D α k τ) = (k : ℂ) ^ 2 := by
  rw [cdotND_self]
  let ν : R3 := WithLp.toLp 2 ![-Real.sin (α / 2), Real.cos (α / 2), 0]
  let μ : R3 := WithLp.toLp 2
    ![Real.sqrt (2 / 3) * Real.cos (α / 2), Real.sqrt (2 / 3) * Real.sin (α / 2), 1 / Real.sqrt 3]
  have hν : ‖ν‖ = 1 := by
    have hsq : ‖ν‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [ν, Real.norm_eq_abs, sq_abs, neg_sq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_pow two_ne_zero, add_zero]
      exact Real.sin_sq_add_cos_sq (α / 2)
    nlinarith [norm_nonneg ν]
  have hμ : ‖μ‖ = 1 := by
    have hsq : ‖μ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [μ, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linear_combination (2 / 3 : ℝ) * Real.cos_sq_add_sin_sq (α / 2)
    nlinarith [norm_nonneg μ]
  have horth : ⟪ν, μ⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ i : Fin 3, μ i * ν i = 0
    rw [Fin.sum_univ_three]
    simp only [μ, ν, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hre : ‖(wedgeCgoVec3D α k τ).re‖ ^ 2 = τ ^ 2 + k ^ 2 := by
    change ‖Real.sqrt (τ ^ 2 + k ^ 2) • ν‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
  have him : ‖(wedgeCgoVec3D α k τ).im‖ ^ 2 = τ ^ 2 := by
    change ‖τ • μ‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hμ, mul_one, sq_abs]
  have hri : ⟪(wedgeCgoVec3D α k τ).re, (wedgeCgoVec3D α k τ).im⟫_ℝ = 0 := by
    change ⟪Real.sqrt (τ ^ 2 + k ^ 2) • ν, τ • μ⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, horth]; ring
  rw [hre, him, hri]; push_cast; ring

private lemma wedgeCgoWave3D_comp_eq_prod (α k τ : ℝ) (y : R3) :
    cgoPlaneWaveND (wedgeCgoVec3D α k τ) (wedgeCLM3D α y) =
      ∏ j : Fin 3, Complex.exp
        ((![-((τ * Real.sqrt (2 / 3) * Real.cos (α / 2) : ℝ) : ℂ) -
              Complex.I * ((Real.sqrt (τ ^ 2 + k ^ 2) * Real.sin (α / 2) : ℝ) : ℂ),
            -((τ * Real.sqrt (2 / 3) * Real.cos (α / 2) : ℝ) : ℂ) +
              Complex.I * ((Real.sqrt (τ ^ 2 + k ^ 2) * Real.sin (α / 2) : ℝ) : ℂ),
            -((τ / Real.sqrt 3 : ℝ) : ℂ)] j) * (y j : ℂ)) := by
  unfold cgoPlaneWaveND evalRND wedgeCgoVec3D wedgeCLM3D
  rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, real_inner_smul_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change Complex.I *
      (((Real.sqrt (τ ^ 2 + k ^ 2) * ∑ i : Fin 3,
          (![y 0 + Real.cos α * y 1, Real.sin α * y 1, y 2] i) *
            (![-Real.sin (α / 2), Real.cos (α / 2), 0] i) : ℝ) : ℂ) +
        Complex.I * ((τ * ∑ i : Fin 3,
          (![y 0 + Real.cos α * y 1, Real.sin α * y 1, y 2] i) *
            (![Real.sqrt (2 / 3) * Real.cos (α / 2),
              Real.sqrt (2 / 3) * Real.sin (α / 2), 1 / Real.sqrt 3] i) : ℝ) : ℂ)) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hsin_sub : Real.sin α * Real.cos (α / 2) - Real.cos α * Real.sin (α / 2) =
      Real.sin (α / 2) := by
    rw [← Real.sin_sub, show α - α / 2 = α / 2 by ring]
  have hcos_sub : Real.cos α * Real.cos (α / 2) + Real.sin α * Real.sin (α / 2) =
      Real.cos (α / 2) := by
    rw [← Real.cos_sub, show α - α / 2 = α / 2 by ring]
  have hs1 : (y 0 + Real.cos α * y 1) * -Real.sin (α / 2) +
      Real.sin α * y 1 * Real.cos (α / 2) + y 2 * 0 =
      -Real.sin (α / 2) * y 0 + Real.sin (α / 2) * y 1 := by
    linear_combination y 1 * hsin_sub
  have hs2 : (y 0 + Real.cos α * y 1) * (Real.sqrt (2 / 3) * Real.cos (α / 2)) +
      Real.sin α * y 1 * (Real.sqrt (2 / 3) * Real.sin (α / 2)) + y 2 * (1 / Real.sqrt 3) =
      Real.sqrt (2 / 3) * Real.cos (α / 2) * y 0 +
      Real.sqrt (2 / 3) * Real.cos (α / 2) * y 1 + (1 / Real.sqrt 3) * y 2 := by
    linear_combination (Real.sqrt (2 / 3) * y 1) * hcos_sub
  rw [hs1, hs2]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma norm_wedgeCgoWave3D_comp (α k τ : ℝ) (y : R3) :
    ‖cgoPlaneWaveND (wedgeCgoVec3D α k τ) (wedgeCLM3D α y)‖ =
      Real.exp (-(τ * Real.sqrt (2 / 3) * Real.cos (α / 2)) * y 0) *
      Real.exp (-(τ * Real.sqrt (2 / 3) * Real.cos (α / 2)) * y 1) *
      Real.exp (-(τ / Real.sqrt 3) * y 2) := by
  rw [wedgeCgoWave3D_comp_eq_prod, Fin.prod_univ_three, norm_mul, norm_mul,
    Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero]

private lemma integrableOn_octant3D_prod_real_aux {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ j : Fin 3, IntegrableOn (f j) (Ioi 0) volume) :
    IntegrableOn (fun x : R3 => ∏ j : Fin 3, f j (x j)) octant3D volume := by
  let posOct : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Ioi (0 : ℝ)
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ⁻¹' octant3D = posOct := by
    ext c; simp [octant3D, posOct]
  have hmp := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage measurableSet_octant3D
  rw [hpre] at hmp
  refine (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).mp ?_
  change Integrable (fun c : Fin 3 → ℝ => ∏ j : Fin 3, f j (c j))
    ((volume : Measure (Fin 3 → ℝ)).restrict posOct)
  have hpi : (volume : Measure (Fin 3 → ℝ)).restrict posOct =
      Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioi 0) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => Ioi 0)
  rw [hpi]
  exact Integrable.fintype_prod hf

private lemma integral_octant3D_wedgeCgoWave3D_comp {α k τ : ℝ}
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hτ : 0 < τ) :
    ∫ y in octant3D, cgoPlaneWaveND (wedgeCgoVec3D α k τ) (wedgeCLM3D α y) =
      ((Real.sqrt 3 /
        (τ * ((2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
          (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2)) : ℝ) : ℂ) := by
  have hcos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set β₁ : ℝ := τ * Real.sqrt (2 / 3) * Real.cos (α / 2)
  set β₂ : ℝ := τ / Real.sqrt 3
  set γ : ℝ := Real.sqrt (τ ^ 2 + k ^ 2) * Real.sin (α / 2)
  have hβ₁ : 0 < β₁ := by positivity
  have hβ₂ : 0 < β₂ := by positivity
  let a : Fin 3 → ℂ := ![-(β₁ : ℂ) - Complex.I * (γ : ℂ), -(β₁ : ℂ) + Complex.I * (γ : ℂ),
    -(β₂ : ℂ)]
  have heq : ∫ y in octant3D, cgoPlaneWaveND (wedgeCgoVec3D α k τ) (wedgeCLM3D α y) =
      ∫ y in octant3D, ∏ j : Fin 3, Complex.exp (a j * (y j : ℂ)) :=
    setIntegral_congr_fun measurableSet_octant3D fun y _ => wedgeCgoWave3D_comp_eq_prod α k τ y
  rw [heq, integral_octant3D_prod (fun j t => Complex.exp (a j * (t : ℂ))), Fin.prod_univ_three]
  have h0 : ∫ t : ℝ in Ioi 0,
      Complex.exp ((-(β₁ : ℂ) - Complex.I * (γ : ℂ)) * (t : ℂ)) =
      1 / ((β₁ : ℂ) + Complex.I * (γ : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β₁ : ℂ) + Complex.I * (γ : ℂ)) (by simpa using hβ₁)
    simpa [sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  have h1 : ∫ t : ℝ in Ioi 0,
      Complex.exp ((-(β₁ : ℂ) + Complex.I * (γ : ℂ)) * (t : ℂ)) =
      1 / ((β₁ : ℂ) - Complex.I * (γ : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β₁ : ℂ) - Complex.I * (γ : ℂ)) (by simpa using hβ₁)
    simpa [sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  have h2 : ∫ t : ℝ in Ioi 0, Complex.exp (-(β₂ : ℂ) * (t : ℂ)) = 1 / (β₂ : ℂ) :=
    integral_Ioi_cexp_neg_mul (a := (β₂ : ℂ)) (by simpa using hβ₂)
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, h0, h1, h2, one_div_mul_one_div]
  have hsum : β₁ ^ 2 + γ ^ 2 =
      (2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 + (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2 := by
    dsimp only [β₁, γ]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
      Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
    ring
  have hmul : ((β₁ : ℂ) + Complex.I * (γ : ℂ)) * ((β₁ : ℂ) - Complex.I * (γ : ℂ)) =
      (((2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
        (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2 : ℝ) : ℂ) := by
    rw [← hsum]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [hmul]
  dsimp only [β₂]
  have hden_pos : 0 < (2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
      (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2 := by
    have : 0 < (2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 := by positivity
    have : 0 ≤ (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2 := by positivity
    linarith
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hdc : (((2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
      (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  push_cast
  field_simp [hs3, hτc, hdc]

/-- **Exact Closed-Form 3D Prismatic Wedge CGO Laplace Integral (`∀ α ∈ (0, π), τ > 0`):**
$$\int_{x \in \mathrm{wedge3D}(\alpha)} e^{i \zeta(\alpha, k, \tau) \cdot x}\,dx
  = \frac{\sqrt{3} \sin\alpha}
         {\tau\bigl(\frac{2}{3}\tau^2 \cos^2(\alpha/2) + (\tau^2 + k^2)\sin^2(\alpha/2)\bigr)}.$$ -/
theorem integral_wedge3D_cgo {α k τ : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) (hτ : 0 < τ) :
    ∫ x in wedge3D α, cgoPlaneWaveND (wedgeCgoVec3D α k τ) x =
      ((Real.sqrt 3 * Real.sin α /
        (τ * ((2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
          (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2)) : ℝ) : ℂ) := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  unfold wedge3D
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_octant3D
    (fun x _ => (wedgeCLM3D α).hasFDerivAt.hasFDerivWithinAt)
    (wedgeCLM3D_injective hα0 hαπ).injOn]
  simp_rw [det_wedgeCLM3D, abs_of_pos hsin, Complex.real_smul]
  rw [integral_const_mul, integral_octant3D_wedgeCgoWave3D_comp hα0 hαπ hτ]
  push_cast; ring

/-- **Explicit 3D Dihedral-Corner Complex-Variety Lower Bound (`∀ α ∈ (0, π)`):**
For EVERY measurable `Ω ⊂ ℝ³` with `HasDihedralCorner3D Ω x₀ U α δ`, EVERY `k : ℝ`, and EVERY
`τ ≥ max (max |k| 1) (192 / (δ * cos(α/2)⁴))`, `ξc = mapComplexVecND U (wedgeCgoVec3D α k τ)`
satisfies `cdotND ξc ξc = k²` and
`exp(-τ ‖x₀‖) * (sin α / (4 τ³)) ≤ ‖domainFourierComplex Ω ξc‖`. -/
theorem dihedral_corner_domain_3D_complex_variety_lower_bound {Ω : Set R3} {x₀ : R3}
    {U : R3 ≃ₗᵢ[ℝ] R3} {α δ k τ : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hcorner : HasDihedralCorner3D Ω x₀ U α δ)
    (hτ : max (max |k| 1) (192 / (δ * Real.cos (α / 2) ^ 4)) ≤ τ) :
    let ξc := mapComplexVecND U (wedgeCgoVec3D α k τ)
    cdotND ξc ξc = (k : ℂ) ^ 2 ∧
      Real.exp (-τ * ‖x₀‖) * (Real.sin α / (4 * τ ^ 3)) ≤ ‖domainFourierComplex Ω ξc‖ := by
  intro ξc
  obtain ⟨hα0, hαπ, hδ, hsub_in, hsub_out⟩ := hcorner
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have hcos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le1 : Real.cos (α / 2) ≤ 1 := Real.cos_le_one _
  have hτ_k : |k| ≤ τ := (le_max_left _ _).trans ((le_max_left _ _).trans hτ)
  have hτ_1 : 1 ≤ τ := (le_max_right _ _).trans ((le_max_left _ _).trans hτ)
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_1
  have hτ_tail : 192 / (δ * Real.cos (α / 2) ^ 4) ≤ τ := (le_max_right _ _).trans hτ
  refine ⟨by rw [cdotND_mapComplexVecND_self, cdotND_wedgeCgoVec3D_self], ?_⟩
  let Ω₁ : Set R3 := (fun y => U.symm (y - x₀)) '' Ω
  have hΩ_eq : Ω = (fun y => x₀ + U y) '' Ω₁ := by
    ext x; constructor
    · intro hx; exact ⟨U.symm (x - x₀), ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
  have hΩ₁_meas : MeasurableSet Ω₁ := by
    let e : R3 ≃ᵐ R3 := (MeasurableEquiv.subRight x₀).trans U.symm.toHomeomorph.toMeasurableEquiv
    exact e.measurableEmbedding.measurableSet_image.mpr hΩ_meas
  have hΩ₁_in : wedgeCorner3D α δ ⊆ Ω₁ := fun y hy =>
    ⟨x₀ + U y, hsub_in ⟨y, hy, rfl⟩, by simp⟩
  have hΩ₁_out : Ω₁ ⊆ wedge3D α := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsub_out hx
    simpa using hy
  let Ω₂ : Set R3 := octant3D ∩ (wedgeCLM3D α) ⁻¹' Ω₁
  have hΩ₂_meas : MeasurableSet Ω₂ :=
    measurableSet_octant3D.inter ((wedgeCLM3D α).continuous.measurable hΩ₁_meas)
  have hΩ₁_img : wedgeCLM3D α '' Ω₂ = Ω₁ := by
    ext x; constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, hyq, rfl⟩ := hΩ₁_out hx
      exact ⟨y, ⟨hyq, hx⟩, rfl⟩
  have hΩ₂_in : cornerCube δ ⊆ Ω₂ := fun y hy =>
    ⟨cornerCube_subset_octant3D δ hy, hΩ₁_in ⟨y, hy, rfl⟩⟩
  have hΩ₂_out : Ω₂ ⊆ octant3D := Set.inter_subset_left
  let w : R3 → ℂ := fun y => cgoPlaneWaveND (wedgeCgoVec3D α k τ) (wedgeCLM3D α y)
  set β₁ : ℝ := τ * Real.sqrt (2 / 3) * Real.cos (α / 2)
  set β₂ : ℝ := τ / Real.sqrt 3
  set β : ℝ := (1 / 2 : ℝ) * τ * Real.cos (α / 2)
  have hβ₁ : 0 < β₁ := by positivity
  have hβ₂ : 0 < β₂ := by positivity
  have hβ : 0 < β := by positivity
  have hβ_le_β₁ : β ≤ β₁ := by
    dsimp only [β, β₁]
    have hs : (1 / 2 : ℝ) ≤ Real.sqrt (2 / 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [mul_pos hτ_pos hcos]
  have hβ_le_β₂ : β ≤ β₂ := by
    dsimp only [β, β₂]
    have hs : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 3 := by
      rw [one_div_le_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : (1 / 2 : ℝ) * τ * Real.cos (α / 2) ≤ (1 / 2 : ℝ) * τ := by nlinarith
    have h2 : (1 / 2 : ℝ) * τ ≤ (1 / Real.sqrt 3) * τ := by nlinarith
    have h3 : (1 / Real.sqrt 3) * τ = τ / Real.sqrt 3 := by ring
    linarith
  have hw_cont : Continuous w :=
    (contDiff_cgoPlaneWaveND (wedgeCgoVec3D α k τ)).continuous.comp (wedgeCLM3D α).continuous
  have hnw_int : IntegrableOn (fun y => ‖w y‖) octant3D volume := by
    have hfun : (fun y : R3 => ‖w y‖) =
        fun y => ∏ j : Fin 3, (![fun t => Real.exp (-β₁ * t), fun t => Real.exp (-β₁ * t),
          fun t => Real.exp (-β₂ * t)] j) (y j) := by
      ext y; rw [norm_wedgeCgoWave3D_comp, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, β₁, β₂]
    rw [hfun]
    refine integrableOn_octant3D_prod_real_aux fun j => ?_
    fin_cases j
    · exact integrableOn_exp_mul_Ioi (by linarith) 0
    · exact integrableOn_exp_mul_Ioi (by linarith) 0
    · exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hw_int : IntegrableOn w octant3D volume :=
    (integrable_norm_iff hw_cont.aestronglyMeasurable).mp hnw_int
  have hsplit : ∫ y in Ω₂, w y = (∫ y in octant3D, w y) - ∫ y in octant3D \ Ω₂, w y := by
    have hdisj : Disjoint Ω₂ (octant3D \ Ω₂) := disjoint_sdiff_self_right
    have hunion : Ω₂ ∪ (octant3D \ Ω₂) = octant3D := Set.union_sdiff_cancel hΩ₂_out
    have hu := setIntegral_union hdisj (measurableSet_octant3D.diff hΩ₂_meas)
      (hw_int.mono_set hΩ₂_out) (hw_int.mono_set Set.sdiff_subset)
    rw [hunion] at hu
    linear_combination -hu
  -- Main term lower bound `1 / (2 τ³) ≤ ‖∫_{octant3D} w‖`:
  have hmain_ge : 1 / (2 * τ ^ 3) ≤ ‖∫ y in octant3D, w y‖ := by
    rw [integral_octant3D_wedgeCgoWave3D_comp hα0 hαπ hτ_pos, Complex.norm_real, Real.norm_eq_abs]
    have hden_pos : 0 < τ * ((2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
        (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2) := by
      have : 0 < (2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 := by positivity
      have : 0 ≤ (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2 := by positivity
      positivity
    rw [abs_of_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) hden_pos)]
    have hk_sq : k ^ 2 ≤ τ ^ 2 := by
      rw [← sq_abs k]; exact pow_le_pow_left₀ (abs_nonneg k) hτ_k 2
    have hden_le : τ * ((2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
        (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2) ≤ 2 * τ ^ 3 := by
      have h1 : (2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
          (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2 ≤
          2 * τ ^ 2 * (Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2) := by
        nlinarith [sq_nonneg (Real.cos (α / 2)), sq_nonneg (Real.sin (α / 2)), sq_nonneg τ]
      rw [Real.cos_sq_add_sin_sq, mul_one] at h1
      nlinarith
    have h1_le_s3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc 1 / (2 * τ ^ 3)
        ≤ Real.sqrt 3 / (2 * τ ^ 3) := div_le_div_of_nonneg_right h1_le_s3 (by positivity)
      _ ≤ Real.sqrt 3 / (τ * ((2 / 3 : ℝ) * τ ^ 2 * Real.cos (α / 2) ^ 2 +
            (τ ^ 2 + k ^ 2) * Real.sin (α / 2) ^ 2)) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) hden_pos hden_le
  -- Bound `‖w y‖ ≤ exp(-β y₀) exp(-β y₁) exp(-β y₂)` on `octant3D`!
  let gdom : R3 → ℝ := fun y => Real.exp (-β * y 0) * Real.exp (-β * y 1) * Real.exp (-β * y 2)
  have hnw_le_gdom : ∀ y ∈ octant3D, ‖w y‖ ≤ gdom y := fun y hy => by
    rw [norm_wedgeCgoWave3D_comp]
    dsimp only [gdom]
    have h0 : Real.exp (-β₁ * y 0) ≤ Real.exp (-β * y 0) :=
      Real.exp_le_exp.mpr (by nlinarith [hy 0])
    have h1 : Real.exp (-β₁ * y 1) ≤ Real.exp (-β * y 1) :=
      Real.exp_le_exp.mpr (by nlinarith [hy 1])
    have h2 : Real.exp (-β₂ * y 2) ≤ Real.exp (-β * y 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hy 2])
    exact mul_le_mul (mul_le_mul h0 h1 (Real.exp_pos _).le (Real.exp_pos _).le) h2
      (Real.exp_pos _).le (by positivity)
  have hlin_int : ∀ i : Fin 3, IntegrableOn (fun y : R3 => y i * gdom y) octant3D volume := by
    intro i
    have hfun : (fun y : R3 => y i * gdom y) =
        fun y => ∏ j : Fin 3, (if j = i then fun t => t * Real.exp (-β * t)
          else fun t => Real.exp (-β * t)) (y j) := by
      ext y; dsimp only [gdom]; rw [Fin.prod_univ_three]
      fin_cases i <;> simp <;> ring
    rw [hfun]
    refine integrableOn_octant3D_prod_real_aux fun j => ?_
    by_cases hji : j = i
    · simpa [hji] using integrableOn_Ioi_mul_exp_neg_mul hβ
    · simpa [hji] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0
  have hlin_eq : ∀ i : Fin 3, ∫ y in octant3D, y i * gdom y = 1 / β ^ 4 := by
    intro i
    have hfun : (fun y : R3 => y i * gdom y) =
        fun y => ∏ j : Fin 3, (if j = i then fun t => t * Real.exp (-β * t)
          else fun t => Real.exp (-β * t)) (y j) := by
      ext y; dsimp only [gdom]; rw [Fin.prod_univ_three]
      fin_cases i <;> simp <;> ring
    rw [hfun, integral_octant3D_prod_real, Fin.prod_univ_three]
    fin_cases i
    · have hc0 : (0 : Fin 3) = ⟨0, by decide⟩ := rfl
      have hc1 : (1 : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      have hc2 : (2 : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      simp only [hc0, hc1, hc2, ↓reduceIte, integral_Ioi_mul_exp_neg_mul hβ,
        integral_Ioi_exp_neg_mul hβ]
      ring
    · have hc0 : (0 : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      have hc1 : (1 : Fin 3) = ⟨1, by decide⟩ := rfl
      have hc2 : (2 : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      simp only [hc0, hc1, hc2, ↓reduceIte, integral_Ioi_mul_exp_neg_mul hβ,
        integral_Ioi_exp_neg_mul hβ]
      ring
    · have hc0 : (0 : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      have hc1 : (1 : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      have hc2 : (2 : Fin 3) = ⟨2, by decide⟩ := rfl
      simp only [hc0, hc1, hc2, ↓reduceIte, integral_Ioi_mul_exp_neg_mul hβ,
        integral_Ioi_exp_neg_mul hβ]
      ring
  have hsum_int : IntegrableOn
      (fun y : R3 => (1 / δ) * (y 0 * gdom y + y 1 * gdom y + y 2 * gdom y)) octant3D volume :=
    Integrable.const_mul
      (IntegrableOn.add (IntegrableOn.add (hlin_int 0) (hlin_int 1)) (hlin_int 2)) (1 / δ)
  have htail_le : ‖∫ y in octant3D \ Ω₂, w y‖ ≤ 1 / (4 * τ ^ 3) := by
    have hsub_sdiff : octant3D \ Ω₂ ⊆ octant3D \ cornerCube δ :=
      Set.sdiff_subset_sdiff_right hΩ₂_in
    have h1 : ‖∫ y in octant3D \ Ω₂, w y‖ ≤ ∫ y in octant3D \ Ω₂, ‖w y‖ :=
      norm_integral_le_integral_norm w
    have h2 : ∫ y in octant3D \ Ω₂, ‖w y‖ ≤ ∫ y in octant3D \ cornerCube δ, ‖w y‖ :=
      setIntegral_mono_set (hnw_int.mono_set Set.sdiff_subset)
        (ae_of_all _ fun y => norm_nonneg (w y)) (Eventually.of_forall hsub_sdiff)
    have h3 : ∫ y in octant3D \ cornerCube δ, ‖w y‖ ≤
        ∫ y in octant3D \ cornerCube δ,
          (1 / δ) * (y 0 * gdom y + y 1 * gdom y + y 2 * gdom y) := by
      refine setIntegral_mono_on (hnw_int.mono_set Set.sdiff_subset)
        (hsum_int.mono_set Set.sdiff_subset)
        (measurableSet_octant3D.diff (measurableSet_cornerCube δ)) fun y hy => ?_
      have hy0 : 0 < y 0 := hy.1 0
      have hy1 : 0 < y 1 := hy.1 1
      have hy2 : 0 < y 2 := hy.1 2
      have hge : δ ≤ y 0 + y 1 + y 2 := by
        by_contra hlt; push Not at hlt
        have h0lt : y 0 < δ := by linarith
        have h1lt : y 1 < δ := by linarith
        have h2lt : y 2 < δ := by linarith
        exact hy.2 fun j => by
          fin_cases j
          · exact ⟨hy0, h0lt⟩
          · exact ⟨hy1, h1lt⟩
          · exact ⟨hy2, h2lt⟩
      have hratio : 1 ≤ (1 / δ) * (y 0 + y 1 + y 2) := by
        rw [one_div_mul_eq_div, one_le_div hδ]; exact hge
      have hgd_nn : 0 ≤ gdom y := by dsimp only [gdom]; positivity
      calc ‖w y‖ ≤ gdom y := hnw_le_gdom y hy.1
        _ = 1 * gdom y := (one_mul _).symm
        _ ≤ ((1 / δ) * (y 0 + y 1 + y 2)) * gdom y :=
            mul_le_mul_of_nonneg_right hratio hgd_nn
        _ = (1 / δ) * (y 0 * gdom y + y 1 * gdom y + y 2 * gdom y) := by ring
    have h4 : ∫ y in octant3D \ cornerCube δ,
          (1 / δ) * (y 0 * gdom y + y 1 * gdom y + y 2 * gdom y) ≤
        ∫ y in octant3D,
          (1 / δ) * (y 0 * gdom y + y 1 * gdom y + y 2 * gdom y) := by
      refine setIntegral_mono_set hsum_int ?_ (Eventually.of_forall Set.sdiff_subset)
      refine (ae_restrict_iff' measurableSet_octant3D).mpr (Eventually.of_forall fun y hy => ?_)
      have hy0 : 0 < y 0 := hy 0
      have hy1 : 0 < y 1 := hy 1
      have hy2 : 0 < y 2 := hy 2
      have hgd_nn : 0 ≤ gdom y := by dsimp only [gdom]; positivity
      positivity
    have h5 : ∫ y in octant3D,
          (1 / δ) * (y 0 * gdom y + y 1 * gdom y + y 2 * gdom y) = 3 / (δ * β ^ 4) := by
      have h01 : IntegrableOn (fun y : R3 => y 0 * gdom y + y 1 * gdom y) octant3D volume :=
        (hlin_int 0).add (hlin_int 1)
      rw [integral_const_mul, integral_add h01 (hlin_int 2),
        integral_add (hlin_int 0) (hlin_int 1), hlin_eq 0, hlin_eq 1, hlin_eq 2]
      ring
    have h6 : 3 / (δ * β ^ 4) ≤ 1 / (4 * τ ^ 3) := by
      have hmul_le : 192 ≤ τ * (δ * Real.cos (α / 2) ^ 4) :=
        (div_le_iff₀ (by positivity)).mp hτ_tail
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp only [β]
      have hpow : ((1 / 2 : ℝ) * τ * Real.cos (α / 2)) ^ 4 =
          (1 / 16 : ℝ) * τ ^ 4 * Real.cos (α / 2) ^ 4 := by ring
      rw [hpow]
      nlinarith [pow_pos hτ_pos 3]
    linarith
  have hΩ₂_ge : 1 / (4 * τ ^ 3) ≤ ‖∫ y in Ω₂, w y‖ := by
    have hrev := norm_sub_norm_le (∫ y in octant3D, w y) (∫ y in octant3D \ Ω₂, w y)
    have hq : 1 / (2 * τ ^ 3) - 1 / (4 * τ ^ 3) = 1 / (4 * τ ^ 3) := by ring
    rw [hsplit]; linarith
  have hΩ₁_norm : ‖domainFourierComplex Ω₁ (wedgeCgoVec3D α k τ)‖ =
      Real.sin α * ‖∫ y in Ω₂, w y‖ := by
    unfold domainFourierComplex
    rw [← hΩ₁_img, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩ₂_meas
      (fun x _ => (wedgeCLM3D α).hasFDerivAt.hasFDerivWithinAt)
      (wedgeCLM3D_injective hα0 hαπ).injOn]
    simp_rw [det_wedgeCLM3D, abs_of_pos hsin, Complex.real_smul]
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin]
  have hΩ_norm : ‖domainFourierComplex Ω ξc‖ =
      Real.exp (-⟪ξc.im, x₀⟫_ℝ) * ‖domainFourierComplex Ω₁ (wedgeCgoVec3D α k τ)‖ := by
    conv_lhs => rw [hΩ_eq]
    rw [domainFourierComplex_rigidMotion]
    have hmap : mapComplexVecND U.symm ξc = wedgeCgoVec3D α k τ := by
      simp [ξc, mapComplexVecND]
    rw [hmap, norm_mul, Complex.norm_exp]
    congr 2
    simp [evalRND, mul_add, mul_left_comm Complex.I]
  have hexp_ge : Real.exp (-τ * ‖x₀‖) ≤ Real.exp (-⟪ξc.im, x₀⟫_ℝ) := by
    refine Real.exp_le_exp.mpr ?_
    have hcs : |⟪ξc.im, x₀⟫_ℝ| ≤ ‖ξc.im‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
    have him : ‖ξc.im‖ = τ := by
      dsimp only [ξc, mapComplexVecND]
      rw [U.norm_map, norm_wedgeCgoVec3D_im α k hτ_pos.le]
    rw [him] at hcs
    linarith [(abs_le.mp hcs).2]
  rw [hΩ_norm, hΩ₁_norm]
  calc Real.exp (-τ * ‖x₀‖) * (Real.sin α / (4 * τ ^ 3))
      = Real.exp (-τ * ‖x₀‖) * (Real.sin α * (1 / (4 * τ ^ 3))) := by ring
    _ ≤ Real.exp (-⟪ξc.im, x₀⟫_ℝ) * (Real.sin α * ‖∫ y in Ω₂, w y‖) :=
        mul_le_mul hexp_ge (mul_le_mul_of_nonneg_left hΩ₂_ge hsin.le)
          (by positivity) (Real.exp_pos _).le

/-- **Unconditional 3D Williams Dihedral-Corner Obstruction (`∀ α ∈ (0, π), k > 0`):**
NO bounded measurable domain `Ω ⊂ ℝ³` with a protruding prismatic corner of ANY dihedral angle
`α ∈ (0, π)` can have ANY Schiffer zero-sphere `HasSchifferZeroSphere Ω k`! -/
theorem dihedral_corner_domain_3D_no_schiffer_zero_sphere {Ω : Set R3} {R : ℝ} {x₀ : R3}
    {U : R3 ≃ₗᵢ[ℝ] R3} {α δ k : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Ω ⊆ closedBall (0 : R3) R) (hcorner : HasDihedralCorner3D Ω x₀ U α δ) :
    ¬ HasSchifferZeroSphere Ω k := by
  intro hzero
  set τ : ℝ := max (max |k| 1) (192 / (δ * Real.cos (α / 2) ^ 4))
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hvar, hlb⟩ :=
    dihedral_corner_domain_3D_complex_variety_lower_bound hΩ_meas hcorner (le_refl τ)
  have h0 := hasSchifferZeroSphere_implies_zero_variety_ND hΩ_meas hΩ_bdd hzero hvar
  rw [h0, norm_zero] at hlb
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hcorner.1 hcorner.2.1
  have hpos : 0 < Real.exp (-τ * ‖x₀‖) * (Real.sin α / (4 * τ ^ 3)) := by positivity
  linarith

/-- Explicit concrete non-box 3D witness: open equilateral triangular prism of side `1` and
height `1` (dihedral corner angle `α = π / 3`). -/
def triangularPrism3D : Set R3 :=
  {x : R3 | 0 < x 1 ∧ x 1 < Real.sqrt 3 * x 0 ∧
    Real.sqrt 3 * x 0 + x 1 < Real.sqrt 3 ∧ 0 < x 2 ∧ x 2 < 1}

/-- **Concrete Non-Box 3D Witness (`α = π / 3`):**
The 3D equilateral triangular prism `triangularPrism3D` has NO Schiffer zero-sphere for ANY
`k > 0`! -/
theorem triangularPrism3D_no_schiffer_zero_sphere {k : ℝ} :
    ¬ HasSchifferZeroSphere triangularPrism3D k := by
  have hmeas : MeasurableSet triangularPrism3D := by
    have heq : triangularPrism3D =
        {x : R3 | 0 < x 1} ∩ ({x : R3 | x 1 < Real.sqrt 3 * x 0} ∩
          ({x : R3 | Real.sqrt 3 * x 0 + x 1 < Real.sqrt 3} ∩
            ({x : R3 | 0 < x 2} ∩ {x : R3 | x 2 < 1}))) := by
      ext x; simp [triangularPrism3D]
    rw [heq]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet.inter
      ((isOpen_lt (EuclideanSpace.proj 1).continuous
        (continuous_const.mul (EuclideanSpace.proj 0).continuous)).measurableSet.inter
        ((isOpen_lt ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
          (EuclideanSpace.proj 1).continuous) continuous_const).measurableSet.inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).measurableSet.inter
            (isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const).measurableSet)))
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hbdd : triangularPrism3D ⊆ closedBall (0 : R3) 3 := by
    intro x ⟨hx1, hx2, hx3, hx4, hx5⟩
    rw [mem_closedBall, dist_zero_right]
    have hx0_pos : 0 < x 0 := by nlinarith
    have hx0_lt : x 0 < 1 := by nlinarith
    have hx1_lt : x 1 < Real.sqrt 3 := by nlinarith
    have hsq : ‖x‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have h1 : x 0 ^ 2 ≤ 1 := by nlinarith
      have h2 : x 1 ^ 2 ≤ 3 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        nlinarith
      have h3 : x 2 ^ 2 ≤ 1 := by nlinarith
      linarith
    nlinarith [norm_nonneg x]
  have hcorner : HasDihedralCorner3D triangularPrism3D 0 (LinearIsometryEquiv.refl ℝ R3)
      (Real.pi / 3) (1 / 2) := by
    refine ⟨by positivity, by linarith [Real.pi_pos], by norm_num, ?_, ?_⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
      have hs3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      change (0 : R3) + wedgeCLM3D (Real.pi / 3) y ∈ triangularPrism3D
      rw [zero_add]
      have hc0 : wedgeCLM3D (Real.pi / 3) y 0 = y 0 + (1 / 2) * y 1 := by
        simp [wedgeCLM3D, Real.cos_pi_div_three]
      have hc1 : wedgeCLM3D (Real.pi / 3) y 1 = (Real.sqrt 3 / 2) * y 1 := by
        simp [wedgeCLM3D, Real.sin_pi_div_three]
      have hc2 : wedgeCLM3D (Real.pi / 3) y 2 = y 2 := by
        simp [wedgeCLM3D]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hc1]; nlinarith
      · rw [hc0, hc1]; nlinarith
      · rw [hc0, hc1]; nlinarith
      · rw [hc2]; exact hy2.1
      · rw [hc2]; linarith [hy2.2]
    · intro x ⟨hx1, hx2, hx3, hx4, hx5⟩
      refine ⟨x, ?_, by simp⟩
      let y : R3 := WithLp.toLp 2 ![x 0 - x 1 / Real.sqrt 3, 2 * x 1 / Real.sqrt 3, x 2]
      have hy0 : y 0 = x 0 - x 1 / Real.sqrt 3 := rfl
      have hy1 : y 1 = 2 * x 1 / Real.sqrt 3 := rfl
      have hy2 : y 2 = x 2 := rfl
      refine ⟨y, ?_, ?_⟩
      · intro j; fin_cases j
        · change 0 < y 0; rw [hy0, sub_pos, div_lt_iff₀ hs3]; linarith
        · change 0 < y 1; rw [hy1]; positivity
        · change 0 < y 2; rw [hy2]; exact hx4
      · ext i; fin_cases i
        · change y 0 + Real.cos (Real.pi / 3) * y 1 = x 0
          rw [hy0, hy1, Real.cos_pi_div_three]; ring
        · change Real.sin (Real.pi / 3) * y 1 = x 1
          rw [hy1, Real.sin_pi_div_three]; field_simp [hs3.ne']
        · change y 2 = x 2; exact hy2
  exact dihedral_corner_domain_3D_no_schiffer_zero_sphere hmeas hbdd hcorner

/-- Every rotated 3D box `boxSetND b L` (`L > 0`) satisfies `HasRightCorner3D` at its lower
corner `x₀ = -(L / 2) ∑ j, b j` with `δ = L`! -/
theorem boxSetND_hasRightCorner3D (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    HasRightCorner3D (boxSetND b L)
      (∑ j : Fin 3, (-L / 2) • b j) b.repr.symm L := by
  let x₀ : R3 := ∑ j : Fin 3, (-L / 2) • b j
  have hU_symm : ∀ x : R3, ∀ j : Fin 3, (b.repr.symm.symm (x - x₀)) j = ⟪b j, x⟫_ℝ + L / 2 := by
    intro x j
    have h1 : (b.repr.symm.symm (x - x₀)) j = ⟪b j, x - x₀⟫_ℝ := by
      rw [LinearIsometryEquiv.symm_symm, b.repr_apply_apply, real_inner_comm]
    have hx0 : ⟪b j, x₀⟫_ℝ = -L / 2 := by
      dsimp only [x₀]
      rw [inner_sum]
      rw [Finset.sum_eq_single j]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
      · intro i _ hij
        rw [real_inner_smul_right, b.orthonormal.2 hij.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, inner_sub_right, hx0]; ring
  refine ⟨hL, ?_, ?_⟩
  · intro x hx j
    have hj := hx j
    rw [hU_symm x j] at hj
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  · intro x hx j
    have hj := hx j
    rw [hU_symm x j]
    linarith [hj.1]

/-- **Corner-CGO Proof of 3D Box Schiffer Rigidity (Zero Sinc-Product Algebra):**
NO 3D box `boxSetND b L` (`L > 0`) admits a `C²` Schiffer overdetermined Neumann eigenfunction
`(Δ + k²) u = 0`, `u|_{∂Q} = c ≠ 0`, `∂_ν u|_{∂Q} = 0` (`k > 0`), proved directly by combining
`box_schiffer_overdetermined_implies_zero_sphere_ND` with Williams' corner obstruction
`right_corner_domain_3D_no_schiffer_zero_sphere`! -/
theorem box_no_schiffer_overdetermined_3D_via_corner (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L k : ℝ} (hL : 0 < L) (hk : 0 < k) {c : ℂ} (hc : c ≠ 0) {u : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ boxSetND b L, Δ u x + (k : ℂ) ^ 2 * u x = 0)
    (hdir : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      u (boxPoint b j (L / 2) y) = c ∧ u (boxPoint b j (-L / 2) y) = c)
    (hneu : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv b j u (boxPoint b j (L / 2) y) = 0 ∧
        dirDeriv b j u (boxPoint b j (-L / 2) y) = 0) :
    False := by
  have hzero : HasSchifferZeroSphere (boxSetND b L) k :=
    ⟨hk, fun ζ hζ =>
      box_schiffer_overdetermined_implies_zero_sphere_ND b hL hk.ne' hc hu hpde hdir hneu
        (by rwa [abs_of_pos hk])⟩
  have hbdd : boxSetND b L ⊆ closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (L / 2)) ^ 2 := by
      have hrepr : ‖x‖ ^ 2 = ∑ j : Fin 3, ⟪b j, x⟫_ℝ ^ 2 := by
        rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]
      rw [hrepr, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hterm : ∀ j : Fin 3, ⟪b j, x⟫_ℝ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
        have hj := hx j
        have habs : |⟪b j, x⟫_ℝ| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ j : Fin 3, ⟪b j, x⟫_ℝ ^ 2
          ≤ ∑ _j : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
        _ = 3 * (L / 2) ^ 2 := by simp
    have hrhs_nn : 0 ≤ Real.sqrt 3 * (L / 2) := by positivity
    nlinarith [norm_nonneg x]
  exact right_corner_domain_3D_no_schiffer_zero_sphere (measurableSet_boxSetND b L) hbdd
    (boxSetND_hasRightCorner3D b hL) hzero

end CornerObstruction3D

/-! ## Section 4: Unified Capstone -/

section Capstone

/-- **Unified Williams Corner Obstruction Capstone (`AH63`):** simultaneously packages:
1. Unconditional complex-variety continuation (`HasSchifferZeroSphere Ω k` implies
   `domainFourierComplex Ω = 0` on `{cdotND ξc ξc = k²}` for every bounded measurable `Ω ⊂ ℝᵈ`),
2. Unconditional 2D corner obstruction `¬ HasSchifferZeroSphere Ω k` for every bounded measurable
   2D domain with ANY protruding convex corner angle `α ∈ (0, π)` (plus triangle witness),
3. Unconditional 3D corner obstruction `¬ HasSchifferZeroSphere Ω k` for every bounded measurable
   3D domain with ANY protruding right corner or arbitrary dihedral-angle corner `α ∈ (0, π)`
   (plus 3D triangular prism witness), and
4. Independent corner-CGO proof of 3D box Schiffer PDE rigidity. -/
theorem schiffer_corner_obstruction_capstone :
    (∀ {d : ℕ} {Ω : Set (Rd d)} {R k : ℝ},
      MeasurableSet Ω → Ω ⊆ closedBall (0 : Rd d) R → HasSchifferZeroSphere Ω k →
      ∀ {ξc : ComplexVec d}, cdotND ξc ξc = (k : ℂ) ^ 2 → domainFourierComplex Ω ξc = 0) ∧
    (∀ {Ω : Set R2} {R : ℝ} {x₀ : R2} {U : R2 ≃ₗᵢ[ℝ] R2} {α δ k : ℝ},
      MeasurableSet Ω → Ω ⊆ closedBall (0 : R2) R → HasConvexCorner2D Ω x₀ U α δ →
      ¬ HasSchifferZeroSphere Ω k) ∧
    (∀ {Ω : Set R3} {R : ℝ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3} {α δ k : ℝ},
      MeasurableSet Ω → Ω ⊆ closedBall (0 : R3) R → HasDihedralCorner3D Ω x₀ U α δ →
      ¬ HasSchifferZeroSphere Ω k) ∧
    (∀ {k : ℝ}, ¬ HasSchifferZeroSphere equilateralTriangle2D k ∧
      ¬ HasSchifferZeroSphere triangularPrism3D k) ∧
    (∀ (b : OrthonormalBasis (Fin 3) ℝ R3) {L k : ℝ}, 0 < L → 0 < k →
      ∀ {c : ℂ}, c ≠ 0 → ∀ {u : R3 → ℂ}, ContDiff ℝ 2 u →
      (∀ x ∈ boxSetND b L, Δ u x + (k : ℂ) ^ 2 * u x = 0) →
      (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        u (boxPoint b j (L / 2) y) = c ∧ u (boxPoint b j (-L / 2) y) = c) →
      (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        dirDeriv b j u (boxPoint b j (L / 2) y) = 0 ∧
          dirDeriv b j u (boxPoint b j (-L / 2) y) = 0) → False) :=
  ⟨@hasSchifferZeroSphere_implies_zero_variety_ND,
   @convex_corner_domain_2D_no_schiffer_zero_sphere,
   @dihedral_corner_domain_3D_no_schiffer_zero_sphere,
   fun {_} => ⟨equilateralTriangle2D_no_schiffer_zero_sphere,
     triangularPrism3D_no_schiffer_zero_sphere⟩,
   @box_no_schiffer_overdetermined_3D_via_corner⟩

end Capstone

end MathlibExt.Analysis.Scattering.SchifferCornerObstruction
