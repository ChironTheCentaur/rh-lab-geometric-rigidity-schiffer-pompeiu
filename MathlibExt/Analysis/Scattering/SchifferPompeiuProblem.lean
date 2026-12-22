/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Pi
public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.BackscatteringUniqueness

/-!
# Schiffer's Conjecture and the Pompeiu Problem (`AH47`)

This module formalizes the core analytic, spectral, and geometric theory of **Pompeiu's Problem
(1929)** and **Schiffer's Overdetermined Neumann Eigenvalue Conjecture (1950s)** (Brown–Schreiber–
Taylor 1973, Williams 1976, Berenstein 1980, Zalcman 1972/1992):

1. **Section 1 — Pompeiu Property, Rigid-Motion Equivariance & Exact Box Schiffer-PDE Bridge:**
   - `domainFourier Ω ζ = ∫_{x ∈ Ω} exp(-i ⟨x, ζ⟩) dx`, `HasPompeiuProperty Ω`,
     `HasSchifferZeroSphere Ω k`, and rigid-motion equivariance `domainFourier_comp_isometry`.
   - `not_hasPompeiuProperty_of_zero_sphere`: any domain `Ω ⊂ ℝᵈ` (`d ≥ 1`) whose Fourier transform
     vanishes on a sphere `‖ζ‖ = k > 0` fails the Pompeiu property.
   - `box_schiffer_overdetermined_implies_zero_sphere_ND`: exact Green's-identity PDE-to-Fourier
     bridge showing that any `C²` solution to Schiffer's overdetermined Neumann problem
     `(Δ + k²) u = 0` in `boxSetND b L` with `u = c ≠ 0` and `∂_ν u = 0` on `∂(boxSetND b L)`
     forces `domainFourier (boxSetND b L) ζ = 0` on the ENTIRE sphere `‖ζ‖ = k`.
2. **Section 2 — 3D Ball Exact Fourier Transform, Infinite Roots of `tan t = t`, Ball Pompeiu
   Failure & Explicit Radial Schiffer Neumann Eigenfunctions:**
   - `ball3D_domainFourier_eq`: exact 3D ball Fourier transform via `AH45`'s spherical sine
     transform: `domainFourier (closedBall 0 R) ζ = (4π / ‖ζ‖³) (sin(‖ζ‖ R) - ‖ζ‖ R cos(‖ζ‖ R))`.
   - `exists_infinite_schiffer_ball_roots`: IVT proof of infinitely many roots
     `t_n ∈ (n π, n π + π / 2)` (`∀ n ≥ 1`) of `sin t = t cos t`.
   - `ball3D_hasSchifferZeroSphere_of_root` & `ball3D_not_hasPompeiuProperty`: every 3D ball fails
     the Pompeiu property with infinitely many Schiffer zero-spheres `k_n = t_n / R`.
   - `ball3D_explicit_schiffer_neumann_eigenfunction`: explicit 3D spherical-Bessel Neumann
     eigenfunction `u_n(x) = sin(k_n ‖x‖) / (k_n ‖x‖)` solving `(Δ + k_n²) u_n = 0` on `ℝ³ \ {0}`,
     `u_n|_{∂B_R} = cos t_n`, `∂_ν u_n|_{∂B_R} = 0`, and `u_n(0) = 1 ≠ cos t_n`.
3. **Section 3 — Complete Schiffer / Pompeiu Rigidity for ALL Cuboids & Boxes in `ℝᵈ` (`∀ d ≥ 2`):**
   - `rectBox_domainFourier_eq_prod`: exact product-of-sincs formula for `domainFourier (rectBox a)`
     in every dimension `d`.
   - `rectBox_no_schiffer_zero_sphere_ND`, `rotatedBox_no_schiffer_zero_sphere_ND`, and
     `boxSetND_no_schiffer_zero_sphere_ND`: NO box/cuboid in `ℝᵈ` (`d ≥ 2`) has ANY Schiffer
     zero-sphere (`∀ k > 0`).
   - `box_no_schiffer_overdetermined_eigenfunction_ND`: NO box `boxSetND b L` in `ℝᵈ` (`d ≥ 2`)
     admits ANY `C²` Schiffer overdetermined Neumann eigenfunction (`c ≠ 0, k > 0`).
4. **Section 4 — Complete Schiffer / Pompeiu Rigidity for Non-Spherical Ellipsoids (`∀ d ≥ 2`):**
   - `ellipsoid_domainFourier_eq`: affine change of variables
     `domainFourier (A '' closedBall 0 1) ζ = |det A| * domainFourier (closedBall 0 1) (A† ζ)`.
   - `ellipsoid_no_schiffer_zero_sphere_ND`: NO non-spherical ellipsoid in `ℝᵈ` (`d ≥ 2`) has ANY
     Schiffer zero-sphere (`∀ k > 0`), proved via connected sphere image + 1D entire continuation!
5. **Section 5 — Zalcman's 3D Two-Ball `{B_R, B_{2R}}` Pompeiu Theorem:**
   - `two_ball_no_common_zero_sphere_3D`: `sin t = t cos t ∧ sin(2t) = 2t cos(2t) ⟹ False`
     (`t > 0`), so `B_R` and `B_{2R}` share NO nonzero Fourier zero!
   - `two_ball_pompeiu_uniqueness_3D`: every continuous `L¹` (and every `L¹ ∩ L²`) function on `ℝ³`
     whose integrals over all translates of `B_R` and `B_{2R}` vanish is identically zero!
6. **Section 6 — Unified Master Capstone (`schiffer_pompeiu_problem_capstone`).**
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Real Complex Set Metric Laplacian
open scoped BigOperators FourierTransform InnerProductSpace ENNReal

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.BackscatteringUniqueness
  (bornBackscatter radial_bornBackscatter_eq_sine_transform)

namespace MathlibExt.Analysis.Scattering.SchifferPompeiuProblem

/-! ## Section 1: Pompeiu Property, Rigid-Motion Equivariance & Box Schiffer-PDE Bridge -/

section PompeiuAndBoxPDEBridge

/-- **Domain Fourier Transform** of a subset `Ω ⊂ ℝᵈ` at wavevector `ζ ∈ ℝᵈ`:
`domainFourier Ω ζ = ∫_{x ∈ Ω} exp(-i ⟨x, ζ⟩) dx`. -/
def domainFourier {d : ℕ} (Ω : Set (Rd d)) (ζ : Rd d) : ℂ :=
  ∫ x in Ω, Complex.exp (-Complex.I * ((⟪x, ζ⟫_ℝ : ℝ) : ℂ))

/-- **Pompeiu Property** for a single domain `Ω ⊂ ℝᵈ`:
every continuous function `f : ℝᵈ → ℂ` whose integrals over all rigid motions `a + O(Ω)`
vanish must be identically zero. -/
def HasPompeiuProperty {d : ℕ} (Ω : Set (Rd d)) : Prop :=
  ∀ f : Rd d → ℂ, Continuous f →
    (∀ (O : Rd d ≃ₗᵢ[ℝ] Rd d) (a : Rd d),
      ∫ x in (fun y => a + O y) '' Ω, f x = 0) →
    f = 0

/-- **Schiffer Zero-Sphere Condition:** `Ω ⊂ ℝᵈ` has a spherical zero set of radius `k > 0`
in Fourier space (`∀ ζ, ‖ζ‖ = k → domainFourier Ω ζ = 0`). -/
def HasSchifferZeroSphere {d : ℕ} (Ω : Set (Rd d)) (k : ℝ) : Prop :=
  0 < k ∧ ∀ ζ : Rd d, ‖ζ‖ = k → domainFourier Ω ζ = 0

/-- Rigid-motion change of variables for set integrals on `ℝᵈ` (`y = a + O x`). -/
lemma setIntegral_rigidMotion {d : ℕ} (Ω : Set (Rd d)) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (a : Rd d)
    (f : Rd d → ℂ) :
    ∫ y in (fun x => a + O x) '' Ω, f y = ∫ x in Ω, f (a + O x) := by
  let T : Rd d ≃ᵐ Rd d :=
    O.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft a)
  have hT_mp : MeasurePreserving T volume volume :=
    O.measurePreserving.trans (measurePreserving_add_left volume a)
  exact hT_mp.setIntegral_image_emb T.measurableEmbedding f Ω

/-- **Rigid-Motion Equivariance of `domainFourier`:**
`domainFourier (a + O(Ω)) ζ = exp(-i ⟨a, ζ⟩) * domainFourier Ω (O.symm ζ)`. -/
theorem domainFourier_comp_isometry {d : ℕ} (Ω : Set (Rd d)) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (a ζ : Rd d) :
    domainFourier ((fun x => a + O x) '' Ω) ζ =
      Complex.exp (-Complex.I * ((⟪a, ζ⟫_ℝ : ℝ) : ℂ)) * domainFourier Ω (O.symm ζ) := by
  unfold domainFourier
  rw [setIntegral_rigidMotion Ω O a, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hinner : ⟪a + O x, ζ⟫_ℝ = ⟪a, ζ⟫_ℝ + ⟪x, O.symm ζ⟫_ℝ := by
    rw [inner_add_left]
    congr 1
    simpa [LinearIsometryEquiv.apply_symm_apply] using O.inner_map_map x (O.symm ζ)
  rw [hinner, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Brown–Schreiber–Taylor / Zalcman Failure Criterion:**
if `Ω ⊂ ℝᵈ` (`d ≥ 1`) has a Schiffer zero-sphere of radius `k > 0`, then `Ω` does NOT have the
Pompeiu property (witnessed by the non-zero plane wave `f(y) = exp(-i ⟨y, k • e₀⟩)`). -/
theorem not_hasPompeiuProperty_of_zero_sphere {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Rd d)} {k : ℝ}
    (hzero : HasSchifferZeroSphere Ω k) :
    ¬ HasPompeiuProperty Ω := by
  intro hPomp
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : Rd d := EuclideanSpace.basisFun (Fin d) ℝ i0
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i0
  let ζ₀ : Rd d := k • e0
  have hζ₀ : ‖ζ₀‖ = k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hzero.1, he0, mul_one]
  let f : Rd d → ℂ := fun y => Complex.exp (-Complex.I * ((⟪y, ζ₀⟫_ℝ : ℝ) : ℂ))
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hf_int0 : ∀ (O : Rd d ≃ₗᵢ[ℝ] Rd d) (a : Rd d),
      ∫ y in (fun x => a + O x) '' Ω, f y = 0 := fun O a => by
    change domainFourier ((fun x => a + O x) '' Ω) ζ₀ = 0
    rw [domainFourier_comp_isometry Ω O a ζ₀]
    have hnorm : ‖O.symm ζ₀‖ = k := by rw [LinearIsometryEquiv.norm_map, hζ₀]
    rw [hzero.2 (O.symm ζ₀) hnorm, mul_zero]
  have hf0 := congrFun (hPomp f hf_cont hf_int0) 0
  simp [f] at hf0

/-- **Exact Box Schiffer-PDE-to-Fourier-Sphere Bridge (`∀ d = m + 1`):**
if `u : Rd (m + 1) → ℂ` is `C²` and solves Schiffer's overdetermined Neumann eigenvalue problem
on the box `boxSetND b L` (`L > 0`, `k ≠ 0`):
- `(Δ + k²) u = 0` on `boxSetND b L`,
- `u = c` (`c ≠ 0`) on all `2 (m + 1)` faces of `∂(boxSetND b L)`,
- `∂_ν u = 0` on all `2 (m + 1)` faces of `∂(boxSetND b L)`,
then `domainFourier (boxSetND b L) ζ = 0` on the ENTIRE sphere `‖ζ‖ = |k|`! -/
theorem box_schiffer_overdetermined_implies_zero_sphere_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L k : ℝ} (hL : 0 < L) (hk : k ≠ 0)
    {c : ℂ} (hc : c ≠ 0) {u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ boxSetND b L, Δ u x + (k : ℂ) ^ 2 * u x = 0)
    (hdir : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      u (boxPoint b j (L / 2) y) = c ∧ u (boxPoint b j (-L / 2) y) = c)
    (hneu : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv b j u (boxPoint b j (L / 2) y) = 0 ∧
        dirDeriv b j u (boxPoint b j (-L / 2) y) = 0)
    {ζ : Rd (m + 1)} (hζ : ‖ζ‖ = |k|) :
    domainFourier (boxSetND b L) ζ = 0 := by
  -- Real plane wave `v(x) = exp(-i ⟨x, ζ⟩) = cgoPlaneWaveND ⟨-ζ, 0⟩ x`.
  let ξc : ComplexVec (m + 1) := ⟨-ζ, 0⟩
  let v : Rd (m + 1) → ℂ := cgoPlaneWaveND ξc
  have hv_eq : ∀ x : Rd (m + 1), v x = Complex.exp (-Complex.I * ((⟪x, ζ⟫_ℝ : ℝ) : ℂ)) :=
    fun x => by
      dsimp only [v, cgoPlaneWaveND, evalRND, ξc]
      rw [inner_neg_left, inner_zero_left, real_inner_comm]
      congr 1; push_cast; ring
  have hv_cd : ContDiff ℝ 2 v := contDiff_cgoPlaneWaveND ξc
  have hcdot : cdotND ξc ξc = (k : ℂ) ^ 2 := by
    simp only [cdotND, ξc, inner_neg_left, inner_neg_right, neg_neg, inner_zero_left,
      inner_zero_right, real_inner_self_eq_norm_sq, hζ, sq_abs]
    push_cast; ring
  have hv_pde : ∀ x : Rd (m + 1), Δ v x + (k : ℂ) ^ 2 * v x = 0 := fun x => by
    have h := laplacian_cgoPlaneWaveND ξc x
    rwa [hcdot] at h
  -- Green's Helmholtz identity gives `boxBoundaryFluxND b L u v = 0`:
  have hflux0 : boxBoundaryFluxND b L u v = 0 := by
    have hg := box_helmholtz_greens_identity_ND b hL k hu hv_cd
    rw [← hg]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [hpde x hx, hv_pde x, mul_zero, zero_mul, sub_self]
  -- Using `u = c` and `∂_j u = 0` on all faces: `boxBoundaryFluxND = c * boxOutwardFluxND 1 v`.
  have hflux_eq : boxBoundaryFluxND b L u v = c * boxOutwardFluxND b L (fun _ => 1) v := by
    unfold boxBoundaryFluxND boxOutwardFluxND
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y hy => ?_
    unfold boxFaceWronskian
    rw [(hdir j y hy).1, (hdir j y hy).2, (hneu j y hy).1, (hneu j y hy).2]
    ring
  -- By Green's first identity with `1`: `boxOutwardFluxND b L 1 v = ∫ Δ v = -k² * domainFourier`.
  have hout : boxOutwardFluxND b L (fun _ => 1) v =
      -((k : ℂ) ^ 2) * domainFourier (boxSetND b L) ζ := by
    have h1 := box_greens_first_identity_ND b hL (u := fun _ => (1 : ℂ)) contDiff_const hv_cd
    rw [← h1]
    unfold domainFourier
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
    have hd0 : ∀ j : Fin (m + 1), dirDeriv b j (fun _ : Rd (m + 1) => (1 : ℂ)) x = 0 :=
      fun j => by simp [dirDeriv]
    have hlap : Δ v x = -((k : ℂ) ^ 2) * v x := by
      have h := hv_pde x
      linear_combination h
    simp only [hd0, zero_mul, Finset.sum_const_zero, add_zero, one_mul, hlap, hv_eq x]
  rw [hflux_eq, hout] at hflux0
  have hck : c * -((k : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero hc (neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk)))
  have hprod : (c * -((k : ℂ) ^ 2)) * domainFourier (boxSetND b L) ζ = 0 := by
    linear_combination hflux0
  exact (mul_eq_zero.mp hprod).resolve_left hck

end PompeiuAndBoxPDEBridge

/-! ## Section 2: 3D Ball Fourier Transform, Roots of `tan t = t` & Explicit Eigenfunctions -/

section Ball3DSchiffer

/-- **Exact 3D Ball Domain Fourier Transform (`∀ R > 0, ζ ≠ 0`):**
$$\int_{B_R(0)} e^{-i \langle x, \zeta \rangle}\,dx
  = \frac{4\pi}{\|\zeta\|^3}\bigl(\sin(\|\zeta\| R) - \|\zeta\| R \cos(\|\zeta\| R)\bigr).$$ -/
theorem ball3D_domainFourier_eq {R : ℝ} (hR : 0 < R) {ζ : R3} (hζ : ζ ≠ 0) :
    domainFourier (closedBall (0 : R3) R) ζ =
      (((4 * π / ‖ζ‖ ^ 3) * (Real.sin (‖ζ‖ * R) - ‖ζ‖ * R * Real.cos (‖ζ‖ * R)) : ℝ) : ℂ) := by
  let q₀ : ℝ → ℂ := fun r => if r ≤ R then 1 else 0
  let q : R3 → ℂ := fun x => q₀ ‖x‖
  let s : ℝ := ‖ζ‖
  have hs : 0 < s := norm_pos_iff.mpr hζ
  let θ : R3 := (-(s⁻¹) : ℝ) • ζ
  have hθ : ‖θ‖ = 1 := by
    dsimp only [θ]
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    exact inv_mul_cancel₀ hs.ne'
  -- Link `domainFourier (closedBall 0 R) ζ` to `-bornBackscatter 3 q (s / 2) θ`:
  have hlink : domainFourier (closedBall (0 : R3) R) ζ = -bornBackscatter 3 q (s / 2) θ := by
    unfold domainFourier bornBackscatter
    rw [neg_neg, ← integral_indicator measurableSet_closedBall]
    congr 1
    ext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · have hle : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
      have hphase : 2 * (s / 2) * ⟪x, θ⟫_ℝ = -⟪x, ζ⟫_ℝ := by
        simp only [θ, inner_smul_right]
        field_simp [hs.ne']
      simp [q, q₀, hle, hphase, neg_mul]
    · have hgt : ¬ ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
      simp [q, q₀, hgt]
  rw [hlink]
  -- Apply `AH45`'s `radial_bornBackscatter_eq_sine_transform`:
  have hq_meas : AEStronglyMeasurable q₀ (volume.restrict (Ioc 0 R)) := by
    have heq : EqOn q₀ (fun _ => (1 : ℂ)) (Ioc 0 R) := fun r hr => by simp [q₀, hr.2]
    exact aestronglyMeasurable_const.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => (heq hr).symm))
  have hq_int : IntegrableOn (fun r : ℝ => r ^ 2 * ‖q₀ r‖) (Ioc 0 R) volume := by
    have hcont : ContinuousOn (fun r : ℝ => r ^ 2 * (1 : ℝ)) (Icc 0 R) :=
      (continuous_pow 2).continuousOn.mul continuousOn_const
    refine (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self |>.congr_fun
      (fun r hr => by simp [q₀, hr.2]) measurableSet_Ioc
  have hsine := radial_bornBackscatter_eq_sine_transform hR (q := q) (q₀ := q₀)
    (fun _ => rfl) (fun r hr => by simp [q₀, not_le.mpr hr]) hq_meas hq_int hθ
    (div_ne_zero hs.ne' two_ne_zero)
  rw [hsine, neg_mul, neg_neg]
  -- Evaluate `∫ r in 0..R, r * sin(s * r) dr` by FTC!
  have hint_eq : ∫ r in (0 : ℝ)..R, (r : ℂ) * q₀ r * (Real.sin (2 * (s / 2) * r) : ℂ) =
      (((Real.sin (s * R) - s * R * Real.cos (s * R)) / s ^ 2 : ℝ) : ℂ) := by
    have hcon : ∫ r in (0 : ℝ)..R, (r : ℂ) * q₀ r * (Real.sin (2 * (s / 2) * r) : ℂ) =
        ∫ r in (0 : ℝ)..R, ((r * Real.sin (s * r) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
      rw [Set.uIoc_of_le hR.le] at hr
      have h2 : 2 * (s / 2) * r = s * r := by ring
      simp [q₀, hr.2, h2]
    rw [hcon, intervalIntegral.integral_ofReal]
    congr 1
    let F : ℝ → ℝ := fun r => Real.sin (s * r) / s ^ 2 - r * Real.cos (s * r) / s
    have hFderiv : ∀ r : ℝ, HasDerivAt F (r * Real.sin (s * r)) r := fun r => by
      have h1 : HasDerivAt (fun r => Real.sin (s * r)) (Real.cos (s * r) * s) r := by
        simpa [mul_comm] using ((hasDerivAt_id r).const_mul s).sin
      have h2 : HasDerivAt (fun r => Real.cos (s * r)) (-Real.sin (s * r) * s) r := by
        simpa [mul_comm] using ((hasDerivAt_id r).const_mul s).cos
      have h3 : HasDerivAt (fun r => r * Real.cos (s * r))
          (1 * Real.cos (s * r) + r * (-Real.sin (s * r) * s)) r :=
        (hasDerivAt_id r).mul h2
      have h4 := (h1.div_const (s ^ 2)).sub (h3.div_const s)
      refine h4.congr_deriv ?_
      field_simp [hs.ne']
      ring
    have hcont : Continuous (fun r : ℝ => r * Real.sin (s * r)) :=
      continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hFderiv r)
      (hcont.intervalIntegrable 0 R)]
    dsimp only [F]
    simp only [mul_zero, Real.sin_zero, zero_div, zero_mul, sub_zero]
    field_simp [hs.ne']
  rw [hint_eq]
  push_cast
  have h2s : (2 * π / (s / 2) : ℂ) = 4 * π / s := by
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp [hsc]; ring
  rw [h2s]
  dsimp only [s]
  have hsc : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hsc]

/-- **Infinitely Many Roots of `tan t = t` (`sin t = t cos t`):**
for EVERY positive integer `n ≥ 1`, there exists `t ∈ (n π, n π + π / 2)` satisfying
`Real.sin t = t * Real.cos t`! -/
theorem exists_infinite_schiffer_ball_roots (n : ℕ) (hn : 1 ≤ n) :
    ∃ t ∈ Set.Ioo ((n : ℝ) * π) ((n : ℝ) * π + π / 2), Real.sin t = t * Real.cos t := by
  let g : ℝ → ℝ := fun u => Real.sin u - ((n : ℝ) * π + u) * Real.cos u
  have hg_cont : ContinuousOn g (Icc 0 (π / 2)) :=
    (Real.continuous_sin.sub
      ((continuous_const.add continuous_id).mul Real.continuous_cos)).continuousOn
  have hg0 : g 0 < 0 := by
    dsimp only [g]
    rw [Real.sin_zero, Real.cos_zero, add_zero, mul_one, zero_sub]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    linarith [mul_pos hn_pos Real.pi_pos]
  have hg1 : 0 < g (π / 2) := by
    dsimp only [g]
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, sub_zero]
    exact one_pos
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 0) (g (π / 2)) := ⟨hg0, hg1⟩
  have hsub := intermediate_value_Ioo (le_of_lt (div_pos Real.pi_pos two_pos)) hg_cont
  obtain ⟨u, hu, hgu⟩ := hsub hmem
  refine ⟨(n : ℝ) * π + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  have hu_eq : Real.sin u = ((n : ℝ) * π + u) * Real.cos u := sub_eq_zero.mp hgu
  rw [add_comm ((n : ℝ) * π) u, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi,
    add_comm u ((n : ℝ) * π), hu_eq]
  ring

/-- Every positive root `t > 0` of `sin t = t cos t` yields a Schiffer zero-sphere of radius
`t / R` for the 3D ball `closedBall 0 R`. -/
theorem ball3D_hasSchifferZeroSphere_of_root {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hroot : Real.sin t = t * Real.cos t) :
    HasSchifferZeroSphere (closedBall (0 : R3) R) (t / R) := by
  refine ⟨div_pos ht hR, fun ζ hζ => ?_⟩
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ ▸ (div_pos ht hR).ne')
  rw [ball3D_domainFourier_eq hR hζ_ne, hζ, div_mul_cancel₀ t hR.ne', hroot, sub_self, mul_zero]
  simp

/-- **3D Balls Fail the Pompeiu Property (`∀ R > 0`):**
every 3D ball `closedBall (0 : R3) R` admits infinitely many Schiffer zero-spheres and fails
`HasPompeiuProperty`. -/
theorem ball3D_not_hasPompeiuProperty {R : ℝ} (hR : 0 < R) :
    ¬ HasPompeiuProperty (closedBall (0 : R3) R) := by
  obtain ⟨t, ht, hroot⟩ := exists_infinite_schiffer_ball_roots 1 le_rfl
  have ht_pos : 0 < t := lt_trans (by simpa using Real.pi_pos) ht.1
  exact not_hasPompeiuProperty_of_zero_sphere (by omega)
    (ball3D_hasSchifferZeroSphere_of_root hR ht_pos hroot)

/-- **Explicit 3D Radial Spherical-Bessel Schiffer Neumann Eigenfunction:**
`u(x) = sin(k ‖x‖) / (k ‖x‖)` (`x ≠ 0`), `u(0) = 1`. -/
def ballSchifferEigenfunc (k : ℝ) (x : R3) : ℂ :=
  if x = 0 then 1 else ((Real.sin (k * ‖x‖) / (k * ‖x‖) : ℝ) : ℂ)

/-- Helper: Fréchet derivative of `y ↦ ‖y‖` on `R3` at `x ≠ 0`. -/
private lemma hasFDerivAt_norm_R3 {x : R3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : R3 => ‖y‖) ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have heq : (fun y : R3 => ‖y‖ ^ 2) = fun y : R3 => ⟪y, y⟫_ℝ :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    refine h.congr_fderiv ?_
    ext v
    simp [two_mul, real_inner_comm]
  have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have hfun : (Real.sqrt ∘ fun y : R3 => ‖y‖ ^ 2) = fun y : R3 => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq (norm_nonneg x)] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- **Explicit 3D Radial Schiffer Overdetermined Neumann Eigenfunction on `B_R`:**
for EVERY `R > 0` and EVERY positive root `t > 0` of `Real.sin t = t * Real.cos t` (infinitely
many by `exists_infinite_schiffer_ball_roots`), let `k = t / R` and `u = ballSchifferEigenfunc k`.
Then `u` satisfies ALL FOUR Schiffer overdetermined Neumann conditions on `B_R`:
1. Exact 3D Helmholtz PDE `(Δ + k²) u(x) = 0` at every `x ≠ 0`;
2. Constant Dirichlet trace on `∂B_R`: `∀ x, ‖x‖ = R → u x = Real.cos t`;
3. Homogeneous Neumann trace on `∂B_R`: `∀ x, ‖x‖ = R → fderiv ℝ u x (R⁻¹ • x) = 0`;
4. Strictly non-constant on `B_R`: `u 0 = 1 ≠ Real.cos t = u (R • e₀)`! -/
theorem ball3D_explicit_schiffer_neumann_eigenfunction {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hroot : Real.sin t = t * Real.cos t) :
    let k : ℝ := t / R
    let u : R3 → ℂ := ballSchifferEigenfunc k
    (∀ x : R3, x ≠ 0 → Δ u x + ((k : ℂ) ^ 2) * u x = 0) ∧
    (∀ x : R3, ‖x‖ = R → u x = (Real.cos t : ℂ)) ∧
    (∀ x : R3, ‖x‖ = R → fderiv ℝ u x ((R⁻¹ : ℝ) • x) = 0) ∧
    (u 0 = 1 ∧ u (R • EuclideanSpace.basisFun (Fin 3) ℝ 0) = (Real.cos t : ℂ) ∧
      u 0 ≠ u (R • EuclideanSpace.basisFun (Fin 3) ℝ 0)) := by
  intro k u
  have hk_pos : 0 < k := div_pos ht hR
  have hk_ne : k ≠ 0 := hk_pos.ne'
  -- Radial profile `g(r) = sin(k r) / (k r)`, its derivative `g'(r) = r * a(r)`, and `a'(r)`:
  let g : ℝ → ℝ := fun r => Real.sin (k * r) / (k * r)
  let a : ℝ → ℝ := fun r => (k * r * Real.cos (k * r) - Real.sin (k * r)) / (k * r ^ 3)
  have hg_deriv : ∀ r : ℝ, r ≠ 0 → HasDerivAt g (r * a r) r := fun r hr => by
    have h1 : HasDerivAt (fun s => Real.sin (k * s)) (Real.cos (k * r) * k) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul k).sin
    have h2 : HasDerivAt (fun s => k * s) k r := by
      simpa using (hasDerivAt_id r).const_mul k
    have hq := h1.div h2 (mul_ne_zero hk_ne hr)
    refine hq.congr_deriv ?_
    dsimp only [a]
    field_simp [hk_ne, hr]
  have ha_deriv : ∀ r : ℝ, r ≠ 0 →
      HasDerivAt a ((-(k ^ 2) * g r - 3 * a r) / r) r := fun r hr => by
    have hcos : HasDerivAt (fun s => Real.cos (k * s)) (-Real.sin (k * r) * k) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul k).cos
    have hsin : HasDerivAt (fun s => Real.sin (k * s)) (Real.cos (k * r) * k) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul k).sin
    have hkr : HasDerivAt (fun s => k * s) k r := by
      simpa using (hasDerivAt_id r).const_mul k
    have hnum : HasDerivAt (fun s => k * s * Real.cos (k * s) - Real.sin (k * s))
        ((k * Real.cos (k * r) + k * r * (-Real.sin (k * r) * k)) - Real.cos (k * r) * k) r :=
      (hkr.mul hcos).sub hsin
    have hden : HasDerivAt (fun s => k * s ^ 3) (k * (3 * r ^ 2)) r := by
      simpa using ((hasDerivAt_pow 3 r).const_mul k)
    have hq := hnum.div hden (mul_ne_zero hk_ne (pow_ne_zero 3 hr))
    refine hq.congr_deriv ?_
    dsimp only [g, a]
    field_simp [hk_ne, hr]
    ring
  -- First Fréchet derivative of `u` on `ℝ³ \ {0}`:
  have hu_fderiv : ∀ x : R3, x ≠ 0 →
      HasFDerivAt u (((a ‖x‖ : ℝ) : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ x))) x := fun x hx => by
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hraw : HasFDerivAt (fun y : R3 => (g ‖y‖ : ℂ))
        (((a ‖x‖ : ℝ) : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ x))) x := by
      have hg_x := (hg_deriv ‖x‖ hr).comp_hasFDerivAt x (hasFDerivAt_norm_R3 hx)
      have hc := Complex.ofRealCLM.hasFDerivAt.comp x hg_x
      refine hc.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      push_cast
      have hmul : (‖x‖ : ℂ) * (a ‖x‖ : ℂ) * ((‖x‖ : ℂ)⁻¹ * (⟪x, v⟫_ℝ : ℂ)) =
          (a ‖x‖ : ℂ) * (⟪x, v⟫_ℝ : ℂ) := by
        have hrc : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
        field_simp [hrc]
      exact hmul
    have hev : u =ᶠ[𝓝 x] fun y : R3 => (g ‖y‖ : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp [u, ballSchifferEigenfunc, g, hy]
    exact hraw.congr_of_eventuallyEq hev
  -- Second Fréchet derivative of `u` on `ℝ³ \ {0}` and exact 3D Laplacian `Δ u + k² u = 0`:
  have hlap : ∀ x : R3, x ≠ 0 → Δ u x + ((k : ℂ) ^ 2) * u x = 0 := fun x hx => by
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hf_ev : fderiv ℝ u =ᶠ[𝓝 x]
        fun y : R3 => ((a ‖y‖ : ℝ) : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ y)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact (hu_fderiv y hy).fderiv
    have ha_y : HasFDerivAt (fun y : R3 => ((a ‖y‖ : ℝ) : ℂ))
        ((((( -(k ^ 2) * g ‖x‖ - 3 * a ‖x‖) / ‖x‖ ^ 2 : ℝ) : ℂ)) •
          (Complex.ofRealCLM.comp (innerSL ℝ x))) x := by
      have ha1 := (ha_deriv ‖x‖ hr).comp_hasFDerivAt x (hasFDerivAt_norm_R3 hx)
      have hc := Complex.ofRealCLM.hasFDerivAt.comp x ha1
      refine hc.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      push_cast
      have hrc : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      field_simp [hrc]
    let L : R3 →L[ℝ] (R3 →L[ℝ] ℂ) :=
      (ContinuousLinearMap.compL ℝ R3 ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ)
    have hL_apply : ∀ y : R3, L y = Complex.ofRealCLM.comp (innerSL ℝ y) := fun y => rfl
    have hprod_fd : HasFDerivAt
        (fun y : R3 => ((a ‖y‖ : ℝ) : ℂ) • L y)
        (ContinuousLinearMap.smulRight
          (((((-(k ^ 2) * g ‖x‖ - 3 * a ‖x‖) / ‖x‖ ^ 2 : ℝ) : ℂ)) •
            (Complex.ofRealCLM.comp (innerSL ℝ x))) (L x) +
          ((a ‖x‖ : ℝ) : ℂ) • L) x := by
      have h1 := ha_y.smul L.hasFDerivAt
      refine h1.congr_fderiv ?_
      ext v w
      rw [add_apply, add_apply, add_apply, add_apply, add_comm]
    have hfd2 := hprod_fd.congr_of_eventuallyEq hf_ev
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
    have hterm : ∀ j : Fin 3,
        iteratedFDeriv ℝ 2 u x ![b j, b j] =
          ((((-(k ^ 2) * g ‖x‖ - 3 * a ‖x‖) / ‖x‖ ^ 2 : ℝ) : ℂ)) * ((x j : ℂ) ^ 2) +
            ((a ‖x‖ : ℝ) : ℂ) := fun j => by
      rw [iteratedFDeriv_two_apply, hfd2.fderiv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, L,
        ContinuousLinearMap.compL_apply, smul_eq_mul]
      have hxj : ⟪x, b j⟫_ℝ = x j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [b, EuclideanSpace.basisFun_apply, dotProduct]
      have hjj : ⟪b j, b j⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      rw [hxj, hjj]
      push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsum_sq : ∑ j : Fin 3, (x j : ℂ) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      have hr_sq : ∑ j : Fin 3, (x j) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
      exact_mod_cast hr_sq
    rw [hsum_sq]
    have hu_x : u x = (g ‖x‖ : ℂ) := by simp [u, ballSchifferEigenfunc, g, hx]
    rw [hu_x]
    have hrc : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    push_cast
    field_simp [hrc]
    ring
  -- Boundary Dirichlet value `u|_{∂B_R} = cos t`:
  have hdir : ∀ x : R3, ‖x‖ = R → u x = (Real.cos t : ℂ) := fun x hx => by
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ hR.ne')
    simp only [u, ballSchifferEigenfunc, hx_ne, ↓reduceIte, hx]
    have hkr : k * R = t := div_mul_cancel₀ t hR.ne'
    rw [hkr, hroot, mul_div_cancel_left₀ _ ht.ne']
  -- Boundary Neumann derivative `∂_ν u|_{∂B_R} = 0`:
  have hneu : ∀ x : R3, ‖x‖ = R → fderiv ℝ u x ((R⁻¹ : ℝ) • x) = 0 := fun x hx => by
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ hR.ne')
    rw [(hu_fderiv x hx_ne).fderiv]
    have haR : a R = 0 := by
      dsimp only [a]
      have hkr : k * R = t := div_mul_cancel₀ t hR.ne'
      rw [hkr, hroot, sub_self, zero_div]
    simp [hx, haR]
  -- Non-constancy on `B_R`:
  have hu0 : u 0 = 1 := by simp [u, ballSchifferEigenfunc]
  have huR : u (R • EuclideanSpace.basisFun (Fin 3) ℝ 0) = (Real.cos t : ℂ) := by
    apply hdir
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, mul_one]
  have hne : u 0 ≠ u (R • EuclideanSpace.basisFun (Fin 3) ℝ 0) := by
    rw [hu0, huR]
    intro heq
    have hcos1 : Real.cos t = 1 := by exact_mod_cast heq.symm
    have hsin0 : Real.sin t = 0 := by
      have h1 := Real.sin_sq_add_cos_sq t
      rw [hcos1, one_pow] at h1
      nlinarith [sq_nonneg (Real.sin t)]
    rw [hsin0, hcos1, mul_one] at hroot
    linarith
  exact ⟨hlap, hdir, hneu, hu0, huR, hne⟩

end Ball3DSchiffer

/-! ## Section 3: Complete Schiffer / Pompeiu Rigidity for ALL Cuboids & Boxes (`∀ d ≥ 2`) -/

section BoxAndCuboidRigidity

/-- Axis-aligned `d`-dimensional closed cuboid `∏_{i} [-a_i, a_i]` in `ℝᵈ`. -/
def rectBox {d : ℕ} (a : Fin d → ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ i : Fin d, x i ∈ Set.Icc (-a i) (a i)}

/-- 1D box Fourier factor `∫_{-L}^L exp(-i s t) dt`. -/
def boxFactor1D (L s : ℝ) : ℂ :=
  if s = 0 then ((2 * L : ℝ) : ℂ) else (((2 * Real.sin (s * L) / s : ℝ) : ℂ))

lemma integral_cexp_Icc_eq_boxFactor1D {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ∫ t in Set.Icc (-L) L, Complex.exp (-Complex.I * ((t * s : ℝ) : ℂ)) = boxFactor1D L s := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  unfold boxFactor1D
  split_ifs with hs
  · subst hs
    simp
    ring
  · let F : ℝ → ℂ := fun t =>
      Complex.exp (-Complex.I * ((t * s : ℝ) : ℂ)) / (-Complex.I * (s : ℂ))
    have hden : -Complex.I * (s : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs)
    have hFderiv : ∀ t : ℝ,
        HasDerivAt F (Complex.exp (-Complex.I * ((t * s : ℝ) : ℂ))) t := fun t => by
      have harg : HasDerivAt (fun r : ℝ => -Complex.I * ((r * s : ℝ) : ℂ))
          (-Complex.I * (s : ℂ)) t := by
        have h1 : HasDerivAt (fun r : ℝ => ((r * s : ℝ) : ℂ)) (s : ℂ) t := by
          have hr : HasDerivAt (fun r : ℝ => r * s) s t := by
            simpa using (hasDerivAt_id t).mul_const s
          exact hr.ofReal_comp
        simpa using h1.const_mul (-Complex.I)
      have hexp := harg.cexp
      have hdiv := hexp.div_const (-Complex.I * (s : ℂ))
      refine hdiv.congr_deriv ?_
      exact mul_div_cancel_right₀ _ hden
    have hcont : Continuous (fun t : ℝ => Complex.exp (-Complex.I * ((t * s : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFderiv t)
      (hcont.intervalIntegrable (-L) L)]
    dsimp only [F]
    have hsin : Complex.exp (-Complex.I * ((L * s : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (((-L) * s : ℝ) : ℂ)) =
        -2 * Complex.I * (Real.sin (s * L) : ℂ) := by
      have h1 : -Complex.I * ((L * s : ℝ) : ℂ) = -((s * L : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : -Complex.I * (((-L) * s : ℝ) : ℂ) = ((s * L : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.ofReal_sin, Complex.sin]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [← sub_div, hsin]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    push_cast
    field_simp [hden, hsc, Complex.I_ne_zero]

/-- **Exact Product-of-Sincs Formula for `domainFourier (rectBox a)` (`∀ d : ℕ`):**
`domainFourier (rectBox a) ζ = ∏ i : Fin d, boxFactor1D (a i) (ζ i)`. -/
theorem rectBox_domainFourier_eq_prod {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ζ : Rd d) :
    domainFourier (rectBox a) ζ = ∏ i : Fin d, boxFactor1D (a i) (ζ i) := by
  unfold domainFourier
  let S : Set (Fin d → ℝ) := Set.univ.pi fun i => Set.Icc (-a i) (a i)
  have hpre : rectBox a = (MeasurableEquiv.toLp 2 (Fin d → ℝ)) '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, fun i _ => hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (Set.mem_univ i)
  rw [hpre]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  rw [hmp.setIntegral_image_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding _ S]
  -- Convert set integral over `Set.univ.pi` to full integral of product of indicator factors:
  have hmeas_S : MeasurableSet S := MeasurableSet.univ_pi fun i => measurableSet_Icc
  rw [← integral_indicator hmeas_S]
  have hfac : (fun y : Fin d → ℝ =>
      S.indicator (fun z : Fin d → ℝ =>
        Complex.exp (-Complex.I *
          ((⟪(MeasurableEquiv.toLp 2 (Fin d → ℝ)) z, ζ⟫_ℝ : ℝ) : ℂ))) y) =
      fun y : Fin d → ℝ =>
        ∏ i : Fin d, (Set.Icc (-a i) (a i)).indicator
          (fun t : ℝ => Complex.exp (-Complex.I * ((t * ζ i : ℝ) : ℂ))) (y i) := by
    ext y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      have hprod_ind : ∏ i : Fin d, (Set.Icc (-a i) (a i)).indicator
          (fun t : ℝ => Complex.exp (-Complex.I * ((t * ζ i : ℝ) : ℂ))) (y i) =
          ∏ i : Fin d, Complex.exp (-Complex.I * ((y i * ζ i : ℝ) : ℂ)) :=
        Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (hy i (Set.mem_univ i)) _
      rw [hprod_ind, ← Complex.exp_sum]
      congr 1
      have hdot : ⟪(MeasurableEquiv.toLp 2 (Fin d → ℝ)) y, ζ⟫_ℝ = ∑ i : Fin d, y i * ζ i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [hdot]
      push_cast
      rw [Finset.mul_sum]
    · rw [Set.indicator_of_notMem hy]
      have hex : ∃ i : Fin d, y i ∉ Set.Icc (-a i) (a i) := by
        by_contra hall
        push Not at hall
        exact hy fun i _ => hall i
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hfac, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Icc, integral_cexp_Icc_eq_boxFactor1D (ha i)]

/-- **Complete Schiffer / Pompeiu Rigidity for ALL Cuboids in `ℝᵈ` (`∀ d ≥ 2, ∀ k > 0`):**
for EVERY `d ≥ 2`, EVERY cuboid `rectBox a` (`∀ i, 0 < a i`), and EVERY radius `k > 0`, there
exists a wavevector `ζ` with `‖ζ‖ = k` such that `domainFourier (rectBox a) ζ ≠ 0`!
Hence NO cuboid in `ℝᵈ` (`d ≥ 2`) has ANY Schiffer zero-sphere! -/
theorem rectBox_no_schiffer_zero_sphere_ND {d : ℕ} (hd : 2 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) {k : ℝ} (hk : 0 < k) :
    ¬ HasSchifferZeroSphere (rectBox a) k := by
  intro ⟨_, hzero⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, hd⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [i0, i1] at hv
    omega
  let e0 : Rd d := EuclideanSpace.basisFun (Fin d) ℝ i0
  let e1 : Rd d := EuclideanSpace.basisFun (Fin d) ℝ i1
  let ζ : ℝ → Rd d := fun t => (k * Real.cos t) • e0 + (k * Real.sin t) • e1
  have hnorm : ∀ t : ℝ, ‖ζ t‖ = k := fun t => by
    have hsq : ‖ζ t‖ ^ 2 = k ^ 2 := by
      dsimp only [ζ]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
        e0, e1, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1,
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.2 hi01,
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.2 hi01.symm]
      nlinarith [Real.cos_sq_add_sin_sq t]
    nlinarith [norm_nonneg (ζ t)]
  -- Show the bad sets of `t ∈ (0, π/2)` where `sin(k a₀ cos t) = 0` or `sin(k a₁ sin t) = 0`
  -- are BOTH FINITE!
  let I : Set ℝ := Set.Ioo 0 (π / 2)
  let B0 : Set ℝ := {t ∈ I | Real.sin (k * Real.cos t * a i0) = 0}
  let B1 : Set ℝ := {t ∈ I | Real.sin (k * Real.sin t * a i1) = 0}
  have hB0_fin : B0.Finite := by
    let N0 : ℕ := Nat.floor (k * a i0 / π) + 1
    let f0 : B0 → Fin N0 := fun t =>
      ⟨Nat.floor (k * Real.cos t.1 * a i0 / π), by
        have hcos_le : Real.cos t.1 ≤ 1 := Real.cos_le_one t.1
        have hle : k * Real.cos t.1 * a i0 / π ≤ k * a i0 / π := by
          refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
          nlinarith [mul_pos hk (ha i0)]
        exact Nat.lt_succ_of_le (Nat.floor_mono hle)⟩
    have hf0_inj : Function.Injective f0 := by
      intro t₁ t₂ heq
      have hcos_eq : Real.cos t₁.1 = Real.cos t₂.1 := by
        obtain ⟨n₁, hn₁⟩ := Real.sin_eq_zero_iff.mp t₁.2.2
        obtain ⟨n₂, hn₂⟩ := Real.sin_eq_zero_iff.mp t₂.2.2
        have hp1 : 0 < k * Real.cos t₁.1 * a i0 / π := by
          have hc1 : 0 < Real.cos t₁.1 :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [t₁.2.1.1, Real.pi_pos], t₁.2.1.2⟩
          exact div_pos (mul_pos (mul_pos hk hc1) (ha i0)) Real.pi_pos
        have hp2 : 0 < k * Real.cos t₂.1 * a i0 / π := by
          have hc2 : 0 < Real.cos t₂.1 :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [t₂.2.1.1, Real.pi_pos], t₂.2.1.2⟩
          exact div_pos (mul_pos (mul_pos hk hc2) (ha i0)) Real.pi_pos
        have hq1 : k * Real.cos t₁.1 * a i0 / π = (n₁ : ℝ) := by
          rw [← hn₁, mul_div_cancel_right₀ _ Real.pi_ne_zero]
        have hq2 : k * Real.cos t₂.1 * a i0 / π = (n₂ : ℝ) := by
          rw [← hn₂, mul_div_cancel_right₀ _ Real.pi_ne_zero]
        have hfl1 : (Nat.floor (k * Real.cos t₁.1 * a i0 / π) : ℝ) = (n₁ : ℝ) := by
          rw [hq1]
          have hnn : 0 ≤ n₁ := by
            have : (0 : ℝ) < (n₁ : ℝ) := hq1 ▸ hp1
            exact_mod_cast this.le
          lift n₁ to ℕ using hnn
          simp
        have hfl2 : (Nat.floor (k * Real.cos t₂.1 * a i0 / π) : ℝ) = (n₂ : ℝ) := by
          rw [hq2]
          have hnn : 0 ≤ n₂ := by
            have : (0 : ℝ) < (n₂ : ℝ) := hq2 ▸ hp2
            exact_mod_cast this.le
          lift n₂ to ℕ using hnn
          simp
        have hfeq : Nat.floor (k * Real.cos t₁.1 * a i0 / π) =
            Nat.floor (k * Real.cos t₂.1 * a i0 / π) := congrArg Fin.val heq
        have hnn_eq : (n₁ : ℝ) = (n₂ : ℝ) := by rw [← hfl1, ← hfl2, hfeq]
        have hmul_eq : (k * a i0) * Real.cos t₁.1 = (k * a i0) * Real.cos t₂.1 := by
          have h1 : k * Real.cos t₁.1 * a i0 = k * Real.cos t₂.1 * a i0 := by
            rw [← hn₁, ← hn₂, hnn_eq]
          linarith
        exact mul_left_cancel₀ (mul_ne_zero hk.ne' (ha i0).ne') hmul_eq
      exact Subtype.ext (Real.strictAntiOn_cos.injOn
        ⟨t₁.2.1.1.le, by linarith [t₁.2.1.2, Real.pi_pos]⟩
        ⟨t₂.2.1.1.le, by linarith [t₂.2.1.2, Real.pi_pos]⟩ hcos_eq)
    exact Set.finite_coe_iff.mp (Finite.of_injective f0 hf0_inj)
  have hB1_fin : B1.Finite := by
    let N1 : ℕ := Nat.floor (k * a i1 / π) + 1
    let f1 : B1 → Fin N1 := fun t =>
      ⟨Nat.floor (k * Real.sin t.1 * a i1 / π), by
        have hsin_le : Real.sin t.1 ≤ 1 := Real.sin_le_one t.1
        have hle : k * Real.sin t.1 * a i1 / π ≤ k * a i1 / π := by
          refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
          nlinarith [mul_pos hk (ha i1)]
        exact Nat.lt_succ_of_le (Nat.floor_mono hle)⟩
    have hf1_inj : Function.Injective f1 := by
      intro t₁ t₂ heq
      have hsin_eq : Real.sin t₁.1 = Real.sin t₂.1 := by
        obtain ⟨n₁, hn₁⟩ := Real.sin_eq_zero_iff.mp t₁.2.2
        obtain ⟨n₂, hn₂⟩ := Real.sin_eq_zero_iff.mp t₂.2.2
        have hp1 : 0 < k * Real.sin t₁.1 * a i1 / π := by
          have hs1 : 0 < Real.sin t₁.1 := Real.sin_pos_of_pos_of_lt_pi t₁.2.1.1
            (by linarith [t₁.2.1.2, Real.pi_pos])
          exact div_pos (mul_pos (mul_pos hk hs1) (ha i1)) Real.pi_pos
        have hp2 : 0 < k * Real.sin t₂.1 * a i1 / π := by
          have hs2 : 0 < Real.sin t₂.1 := Real.sin_pos_of_pos_of_lt_pi t₂.2.1.1
            (by linarith [t₂.2.1.2, Real.pi_pos])
          exact div_pos (mul_pos (mul_pos hk hs2) (ha i1)) Real.pi_pos
        have hq1 : k * Real.sin t₁.1 * a i1 / π = (n₁ : ℝ) := by
          rw [← hn₁, mul_div_cancel_right₀ _ Real.pi_ne_zero]
        have hq2 : k * Real.sin t₂.1 * a i1 / π = (n₂ : ℝ) := by
          rw [← hn₂, mul_div_cancel_right₀ _ Real.pi_ne_zero]
        have hfl1 : (Nat.floor (k * Real.sin t₁.1 * a i1 / π) : ℝ) = (n₁ : ℝ) := by
          rw [hq1]
          have hnn : 0 ≤ n₁ := by
            have : (0 : ℝ) < (n₁ : ℝ) := hq1 ▸ hp1
            exact_mod_cast this.le
          lift n₁ to ℕ using hnn
          simp
        have hfl2 : (Nat.floor (k * Real.sin t₂.1 * a i1 / π) : ℝ) = (n₂ : ℝ) := by
          rw [hq2]
          have hnn : 0 ≤ n₂ := by
            have : (0 : ℝ) < (n₂ : ℝ) := hq2 ▸ hp2
            exact_mod_cast this.le
          lift n₂ to ℕ using hnn
          simp
        have hfeq : Nat.floor (k * Real.sin t₁.1 * a i1 / π) =
            Nat.floor (k * Real.sin t₂.1 * a i1 / π) := congrArg Fin.val heq
        have hnn_eq : (n₁ : ℝ) = (n₂ : ℝ) := by rw [← hfl1, ← hfl2, hfeq]
        have hmul_eq : (k * a i1) * Real.sin t₁.1 = (k * a i1) * Real.sin t₂.1 := by
          have h1 : k * Real.sin t₁.1 * a i1 = k * Real.sin t₂.1 * a i1 := by
            rw [← hn₁, ← hn₂, hnn_eq]
          linarith
        exact mul_left_cancel₀ (mul_ne_zero hk.ne' (ha i1).ne') hmul_eq
      exact Subtype.ext (Real.strictMonoOn_sin.injOn
        ⟨by linarith [t₁.2.1.1, Real.pi_pos], t₁.2.1.2.le⟩
        ⟨by linarith [t₂.2.1.1, Real.pi_pos], t₂.2.1.2.le⟩ hsin_eq)
    exact Set.finite_coe_iff.mp (Finite.of_injective f1 hf1_inj)
  -- Since `I = Ioo 0 (π / 2)` is infinite and `B0 ∪ B1` is finite, pick `t ∈ I \ (B0 ∪ B1)`!
  have hI_inf : I.Infinite := Set.Ioo_infinite (div_pos Real.pi_pos two_pos)
  obtain ⟨t, htI, ht_not⟩ := (hI_inf.sdiff (hB0_fin.union hB1_fin)).nonempty
  have hne0 : Real.sin (k * Real.cos t * a i0) ≠ 0 := fun h => ht_not (Or.inl ⟨htI, h⟩)
  have hne1 : Real.sin (k * Real.sin t * a i1) ≠ 0 := fun h => ht_not (Or.inr ⟨htI, h⟩)
  have hval0 := hzero (ζ t) (hnorm t)
  rw [rectBox_domainFourier_eq_prod ha] at hval0
  -- Every factor `boxFactor1D (a i) (ζ t i)` is NONZERO!
  have hprod_ne : ∏ i : Fin d, boxFactor1D (a i) (ζ t i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hcoord : ζ t i =
        (if i = i0 then k * Real.cos t else 0) + (if i = i1 then k * Real.sin t else 0) := by
      simp [ζ, e0, e1, EuclideanSpace.basisFun_apply]
    by_cases h0 : i = i0
    · subst h0
      have hc : ζ t i0 = k * Real.cos t := by simp [hcoord, hi01]
      have hpos : 0 < k * Real.cos t :=
        mul_pos hk (Real.cos_pos_of_mem_Ioo ⟨by linarith [htI.1, Real.pi_pos], htI.2⟩)
      rw [hc]
      simp only [boxFactor1D, hpos.ne', ↓reduceIte]
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hne0) hpos.ne')
    · by_cases h1 : i = i1
      · subst h1
        have hc : ζ t i1 = k * Real.sin t := by simp [hcoord, hi01.symm]
        have hpos : 0 < k * Real.sin t :=
          mul_pos hk (Real.sin_pos_of_pos_of_lt_pi htI.1 (by linarith [htI.2, Real.pi_pos]))
        rw [hc]
        simp only [boxFactor1D, hpos.ne', ↓reduceIte]
        exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hne1) hpos.ne')
      · have hc : ζ t i = 0 := by simp [hcoord, h0, h1]
        rw [hc]
        simp only [boxFactor1D, ↓reduceIte]
        exact Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (ha i).ne')
  exact hprod_ne hval0

/-- **Rotated & Translated Cuboid Rigidity (`∀ d ≥ 2`):**
NO rigid motion `a₀ + O(rectBox a)` of a cuboid in `ℝᵈ` (`d ≥ 2`) has ANY Schiffer zero-sphere! -/
theorem rotatedBox_no_schiffer_zero_sphere_ND {d : ℕ} (hd : 2 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (a₀ : Rd d) {k : ℝ} (hk : 0 < k) :
    ¬ HasSchifferZeroSphere ((fun x => a₀ + O x) '' rectBox a) k := by
  intro ⟨_, hzero⟩
  apply rectBox_no_schiffer_zero_sphere_ND hd ha hk
  refine ⟨hk, fun ζ hζ => ?_⟩
  have h1 := hzero (O ζ) (by rw [LinearIsometryEquiv.norm_map, hζ])
  rw [domainFourier_comp_isometry, LinearIsometryEquiv.symm_apply_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)

/-- **Any Rotated Cube `boxSetND b L` (`d = m + 1 ≥ 2`) Has NO Schiffer Zero-Sphere!** -/
theorem boxSetND_no_schiffer_zero_sphere_ND {m : ℕ} (hd : 2 ≤ m + 1)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L k : ℝ} (hL : 0 < L) (hk : 0 < k) :
    ¬ HasSchifferZeroSphere (boxSetND b L) k := by
  -- Express `boxSetND b L` as the isometry image of `rectBox (fun _ => L / 2)` up to a null set!
  let O : Rd (m + 1) ≃ₗᵢ[ℝ] Rd (m + 1) :=
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).repr.trans b.repr.symm
  have hO_eq : ∀ y : Rd (m + 1), ∀ j : Fin (m + 1), ⟪b j, O y⟫_ℝ = y j := fun y j => by
    change ⟪b j, b.repr.symm ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).repr y)⟫_ℝ = y j
    rw [← b.repr_apply_apply, b.repr.apply_symm_apply]
    simp [EuclideanSpace.basisFun_repr]
  have hdiff_null :
      volume (O '' rectBox (fun _ : Fin (m + 1) => L / 2) \ boxSetND b L) = 0 := by
    have hsub : O '' rectBox (fun _ : Fin (m + 1) => L / 2) \ boxSetND b L ⊆
        ⋃ j : Fin (m + 1), {x : Rd (m + 1) | ⟪b j, x⟫_ℝ = -L / 2} := by
      rintro x ⟨⟨y, hy, rfl⟩, hxnot⟩
      have hnot_all : ¬ ∀ j : Fin (m + 1), ⟪b j, O y⟫_ℝ ∈ Set.Ioc (-L / 2) (L / 2) := hxnot
      push Not at hnot_all
      obtain ⟨j, hj⟩ := hnot_all
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change ⟪b j, O y⟫_ℝ = -L / 2
      have hmem := hy j
      rw [hO_eq y j] at hj ⊢
      have hle1 : -L / 2 ≤ y j := by linarith [hmem.1]
      have hle2 : y j ≤ L / 2 := hmem.2
      have hnot_lt : ¬ (-L / 2 < y j) := fun hlt => hj ⟨hlt, hle2⟩
      linarith
    refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
    have hhyper : {x : Rd (m + 1) | ⟪b j, x⟫_ℝ = -L / 2} =
        O.symm ⁻¹' {y : Rd (m + 1) | y j = -L / 2} := by
      ext x
      change ⟪b j, x⟫_ℝ = -L / 2 ↔ (O.symm x) j = -L / 2
      rw [← hO_eq (O.symm x) j, O.apply_symm_apply]
    have hmeas_hyp : MeasurableSet {y : Rd (m + 1) | y j = -L / 2} :=
      isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const |>.measurableSet
    rw [hhyper, O.symm.measurePreserving.measure_preimage hmeas_hyp.nullMeasurableSet]
    have hsub_pi : {y : Rd (m + 1) | y j = -L / 2} =
        WithLp.ofLp ⁻¹' Set.univ.pi (fun i => if i = j then {-L / 2} else Set.univ) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hy i
        split_ifs with hi
        · subst hi; exact hy
        · trivial
      · intro h
        simpa using h j
    have hmeas_pi : MeasurableSet
        (Set.univ.pi (fun i : Fin (m + 1) => if i = j then {-L / 2} else Set.univ)) :=
      MeasurableSet.univ_pi fun i => by split_ifs <;> simp
    rw [hsub_pi,
      (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage hmeas_pi.nullMeasurableSet]
    change Measure.pi (fun _ : Fin (m + 1) => (volume : Measure ℝ))
        (Set.univ.pi (fun i : Fin (m + 1) => if i = j then {-L / 2} else Set.univ)) = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hsub_box : boxSetND b L ⊆ O '' rectBox (fun _ : Fin (m + 1) => L / 2) := by
    intro x hx
    refine ⟨O.symm x, fun j => ?_, O.apply_symm_apply x⟩
    have hj := hx j
    rw [← hO_eq (O.symm x) j, O.apply_symm_apply]
    exact ⟨by linarith [hj.1], hj.2⟩
  have hae_eq : (boxSetND b L : Set (Rd (m + 1))) =ᵐ[volume]
      O '' rectBox (fun _ : Fin (m + 1) => L / 2) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, hdiff_null⟩
    rw [Set.sdiff_eq_empty.mpr hsub_box, measure_empty]
  intro ⟨_, hzero⟩
  have hrot := rotatedBox_no_schiffer_zero_sphere_ND hd
    (a := fun _ : Fin (m + 1) => L / 2) (fun _ => half_pos hL) O 0 hk
  apply hrot
  refine ⟨hk, fun ζ hζ => ?_⟩
  have himg : (fun x : Rd (m + 1) => (0 : Rd (m + 1)) + O x) ''
      rectBox (fun _ : Fin (m + 1) => L / 2) =
      O '' rectBox (fun _ : Fin (m + 1) => L / 2) := by simp
  rw [himg]
  unfold domainFourier
  rw [← setIntegral_congr_set hae_eq]
  exact hzero ζ hζ

/-- **NO Box in `ℝᵈ` (`d ≥ 2`) Admits ANY Schiffer Overdetermined Neumann Eigenfunction!**
Combining the PDE Green's-identity bridge (`box_schiffer_overdetermined_implies_zero_sphere_ND`)
with `boxSetND_no_schiffer_zero_sphere_ND`: for EVERY `d = m + 1 ≥ 2`, EVERY orthonormal frame `b`,
EVERY `L > 0`, EVERY `k > 0`, and EVERY nonzero constant `c ≠ 0`, there is NO `C²` function
`u : Rd (m + 1) → ℂ` solving `(Δ + k²) u = 0` in `boxSetND b L` with `u = c` and `∂_ν u = 0`
on `∂(boxSetND b L)`. -/
theorem box_no_schiffer_overdetermined_eigenfunction_ND {m : ℕ} (hd : 2 ≤ m + 1)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    {c : ℂ} (hc : c ≠ 0) {u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ boxSetND b L, Δ u x + (k : ℂ) ^ 2 * u x = 0)
    (hdir : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      u (boxPoint b j (L / 2) y) = c ∧ u (boxPoint b j (-L / 2) y) = c)
    (hneu : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv b j u (boxPoint b j (L / 2) y) = 0 ∧
        dirDeriv b j u (boxPoint b j (-L / 2) y) = 0) :
    False := by
  apply boxSetND_no_schiffer_zero_sphere_ND hd b hL hk
  refine ⟨hk, fun ζ hζ => ?_⟩
  exact box_schiffer_overdetermined_implies_zero_sphere_ND b hL hk.ne' hc hu hpde hdir hneu
    (by rw [hζ, abs_of_pos hk])

end BoxAndCuboidRigidity

/-! ## Section 4: Complete Schiffer / Pompeiu Rigidity for Non-Spherical Ellipsoids (`∀ d ≥ 2`) -/

section EllipsoidRigidity

/-- **Affine Change-of-Variables Formula for Ellipsoid Fourier Transforms (`∀ d`):**
for ANY invertible continuous linear equivalence `A : Rd d ≃L[ℝ] Rd d`,
`domainFourier (A '' closedBall 0 1) ζ = |det A| * domainFourier (closedBall 0 1) (A† ζ)`. -/
theorem ellipsoid_domainFourier_eq {d : ℕ} (A : Rd d ≃L[ℝ] Rd d) (ζ : Rd d) :
    domainFourier (A '' closedBall (0 : Rd d) 1) ζ =
      ((|(A : Rd d →L[ℝ] Rd d).det| : ℝ) : ℂ) *
        domainFourier (closedBall (0 : Rd d) 1)
          ((ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d)) ζ) := by
  unfold domainFourier
  change ∫ x in (A : Rd d →L[ℝ] Rd d) '' closedBall (0 : Rd d) 1,
      Complex.exp (-Complex.I * ((⟪x, ζ⟫_ℝ : ℝ) : ℂ)) = _
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_closedBall
    (fun x _ => (A : Rd d →L[ℝ] Rd d).hasFDerivAt.hasFDerivWithinAt)
    A.injective.injOn]
  simp_rw [Complex.real_smul]
  rw [integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
  congr 2
  exact congrArg (fun r : ℝ => (r : ℂ))
    ((ContinuousLinearMap.adjoint_inner_right (A : Rd d →L[ℝ] Rd d) x ζ).symm)

/-- Helper: `domainFourier (closedBall 0 1)` is radial in EVERY dimension `d ≥ 1`. -/
private lemma ballND_domainFourier_radial {d : ℕ} (hd : 1 ≤ d) {η₁ η₂ : Rd d}
    (hnorm : ‖η₁‖ = ‖η₂‖) :
    domainFourier (closedBall (0 : Rd d) 1) η₁ = domainFourier (closedBall (0 : Rd d) 1) η₂ := by
  by_cases h1 : η₁ = 0
  · subst h1
    have h2 : η₂ = 0 := norm_eq_zero.mp (by simpa using hnorm.symm)
    subst h2; rfl
  · have h2 : η₂ ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr h1)
    have hcard : Module.finrank ℝ (Rd d) = Fintype.card (Fin d) := by simp
    let i0 : Fin d := ⟨0, hd⟩
    have mkFrame : ∀ v : Rd d, ‖v‖ = 1 → ∃ c : OrthonormalBasis (Fin d) ℝ (Rd d), c i0 = v :=
      fun v hv => by
        have hsing : Orthonormal ℝ (({i0} : Set (Fin d)).domRestrict (fun _ => v)) := by
          refine ⟨fun _ => by simpa using hv, fun i j hij => ?_⟩
          exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
        obtain ⟨c, hc⟩ := hsing.exists_orthonormalBasis_extension_of_card_eq hcard
        exact ⟨c, hc i0 (Set.mem_singleton i0)⟩
    have hu1 : ‖(‖η₁‖⁻¹ : ℝ) • η₁‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
    have hu2 : ‖(‖η₂‖⁻¹ : ℝ) • η₂‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h2)]
    obtain ⟨b₁, hb₁⟩ := mkFrame _ hu1
    obtain ⟨b₂, hb₂⟩ := mkFrame _ hu2
    let O : Rd d ≃ₗᵢ[ℝ] Rd d := b₁.repr.trans b₂.repr.symm
    have hO_symm : O.symm η₂ = η₁ := by
      have hO_i0 : O.symm (b₂ i0) = b₁ i0 := by
        dsimp only [O]; simp
      have hη2 : η₂ = ‖η₂‖ • b₂ i0 := by
        rw [hb₂, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2), one_smul]
      have hη1 : η₁ = ‖η₁‖ • b₁ i0 := by
        rw [hb₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1), one_smul]
      rw [hη2, map_smul, hO_i0, ← hnorm, ← hη1]
    have hball : (fun x : Rd d => (0 : Rd d) + O x) '' closedBall (0 : Rd d) 1 =
        closedBall (0 : Rd d) 1 := by
      ext y
      simp only [zero_add, Set.mem_image, mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [O.norm_map]
      · intro hy; exact ⟨O.symm y, by rwa [O.symm.norm_map], O.apply_symm_apply y⟩
    have hcomp := domainFourier_comp_isometry (closedBall (0 : Rd d) 1) O 0 η₂
    rw [hball, hO_symm] at hcomp
    simpa using hcomp.symm

/-- Helper: the 1D complex Fourier profile `F(z) = ∫_{x ∈ B_1} exp(-i z ⟨x, e₀⟩) dx` is ENTIRE
on `ℂ`! -/
private lemma differentiable_ballND_profile {d : ℕ} (hd : 1 ≤ d) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ x in closedBall (0 : Rd d) 1,
        Complex.exp (-Complex.I * z *
          ((⟪x, EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩⟫_ℝ : ℝ) : ℂ))) := by
  let e0 : Rd d := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
  intro z₀
  let F : ℂ → Rd d → ℂ := fun z x => Complex.exp (-Complex.I * z * ((⟪x, e0⟫_ℝ : ℝ) : ℂ))
  let F' : ℂ → Rd d → ℂ := fun z x =>
    (-Complex.I * ((⟪x, e0⟫_ℝ : ℝ) : ℂ)) * Complex.exp (-Complex.I * z * ((⟪x, e0⟫_ℝ : ℝ) : ℂ))
  let B : ℝ := Real.exp (‖z₀‖ + 1)
  have hmeas_F : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (closedBall 0 1)) :=
    Eventually.of_forall fun z =>
      (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)))).aestronglyMeasurable
  have hint_F : Integrable (F z₀) (volume.restrict (closedBall 0 1)) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict (closedBall 0 1)) :=
    ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))))).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (closedBall (0 : Rd d) 1)),
      ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ B := by
    refine (ae_restrict_iff' measurableSet_closedBall).mpr
      (Eventually.of_forall fun x hx z hz => ?_)
    have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    have hin : |⟪x, e0⟫_ℝ| ≤ 1 := by
      calc |⟪x, e0⟫_ℝ| ≤ ‖x‖ * ‖e0‖ := abs_real_inner_le_norm x e0
        _ ≤ 1 * 1 := mul_le_mul hx1 (le_of_eq he0) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        have := norm_add_le (z - z₀) z₀; simpa using this
      linarith
    have hre : (-Complex.I * z * ((⟪x, e0⟫_ℝ : ℝ) : ℂ)).re ≤ ‖z₀‖ + 1 := by
      calc (-Complex.I * z * ((⟪x, e0⟫_ℝ : ℝ) : ℂ)).re
          ≤ ‖-Complex.I * z * ((⟪x, e0⟫_ℝ : ℝ) : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |⟪x, e0⟫_ℝ| := by
            simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖z₀‖ + 1) * 1 := mul_le_mul hz_le hin (abs_nonneg _) (by positivity)
        _ = ‖z₀‖ + 1 := mul_one _
    dsimp only [F', B]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    calc |⟪x, e0⟫_ℝ| * Real.exp (-Complex.I * z * ((⟪x, e0⟫_ℝ : ℝ) : ℂ)).re
        ≤ 1 * Real.exp (‖z₀‖ + 1) :=
          mul_le_mul hin (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) zero_le_one
      _ = Real.exp (‖z₀‖ + 1) := one_mul _
  have hbound_int : Integrable (fun _ : Rd d => B) (volume.restrict (closedBall 0 1)) :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  have hdiff : ∀ᵐ x ∂(volume.restrict (closedBall (0 : Rd d) 1)),
      ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => F w x) (F' z x) z :=
    Eventually.of_forall fun x z _ => by
      have harg : HasDerivAt (fun w : ℂ => -Complex.I * w * ((⟪x, e0⟫_ℝ : ℝ) : ℂ))
          (-Complex.I * ((⟪x, e0⟫_ℝ : ℝ) : ℂ)) z := by
        simpa using (((hasDerivAt_id z).const_mul (-Complex.I)).mul_const
          ((⟪x, e0⟫_ℝ : ℝ) : ℂ))
      simpa [F, F', mul_comm] using harg.cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    hmeas_F hint_F hmeas_F' hbound hbound_int hdiff).2.differentiableAt

/-- **Complete Schiffer / Pompeiu Rigidity for ALL Non-Spherical Ellipsoids (`∀ d ≥ 2`):**
for EVERY `d ≥ 2`, EVERY invertible linear map `A : Rd d ≃L[ℝ] Rd d` whose ellipsoid
`A '' closedBall 0 1` is non-spherical (i.e. `∃ u v, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖A† u‖ ≠ ‖A† v‖`),
and EVERY `k > 0`:
**`¬ HasSchifferZeroSphere (A '' closedBall 0 1) k`**! -/
theorem ellipsoid_no_schiffer_zero_sphere_ND {d : ℕ} (hd : 2 ≤ d)
    (A : Rd d ≃L[ℝ] Rd d) {u v : Rd d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hnonsph : ‖ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d) u‖ ≠
      ‖ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d) v‖)
    {k : ℝ} (hk : 0 < k) :
    ¬ HasSchifferZeroSphere (A '' closedBall (0 : Rd d) 1) k := by
  intro ⟨_, hzero⟩
  let At : Rd d →L[ℝ] Rd d := ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d)
  have hdet_ne : |(A : Rd d →L[ℝ] Rd d).det| ≠ 0 := by
    have hdet : (A : Rd d →L[ℝ] Rd d).det ≠ 0 := by
      have h1 : LinearMap.det
          (((A : Rd d →L[ℝ] Rd d) : Rd d →ₗ[ℝ] Rd d).comp
            ((A.symm : Rd d →L[ℝ] Rd d) : Rd d →ₗ[ℝ] Rd d)) = 1 := by
        have hcomp : (((A : Rd d →L[ℝ] Rd d) : Rd d →ₗ[ℝ] Rd d).comp
            ((A.symm : Rd d →L[ℝ] Rd d) : Rd d →ₗ[ℝ] Rd d)) = LinearMap.id := by
          ext x; simp
        rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      exact left_ne_zero_of_mul_eq_one h1
    exact abs_ne_zero.mpr hdet
  -- Step 1: `domainFourier (closedBall 0 1) (At ζ) = 0` for EVERY `ζ` with `‖ζ‖ = k`.
  have hball0 : ∀ ζ : Rd d, ‖ζ‖ = k → domainFourier (closedBall (0 : Rd d) 1) (At ζ) = 0 :=
    fun ζ hζ => by
      have h := hzero ζ hζ
      rw [ellipsoid_domainFourier_eq A ζ] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hdet_ne)
  -- Step 2: Explicit continuous unit-sphere path `γ : [0, 1] → S^{d-1}` from `u` to `v`!
  have hne_neg : v ≠ -u := by
    intro h
    rw [h, map_neg, norm_neg] at hnonsph
    exact hnonsph rfl
  have hseg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • u + t • v ≠ 0 := fun t ht h0 => by
    have heq : (1 - t) • u = -(t • v) := eq_neg_of_add_eq_zero_left h0
    have hn := congrArg norm heq
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1, hu, hv, mul_one, mul_one] at hn
    have ht_half : t = 1 / 2 := by linarith
    rw [ht_half] at h0
    have hsum0 : (1 / 2 : ℝ) • (u + v) = 0 := by
      rw [smul_add]; convert h0 using 1; norm_num
    have huv : u + v = 0 := (smul_eq_zero.mp hsum0).resolve_left (by norm_num)
    exact hne_neg (eq_neg_of_add_eq_zero_right huv)
  let γ : ℝ → Rd d := fun t => (‖(1 - t) • u + t • v‖⁻¹ : ℝ) • ((1 - t) • u + t • v)
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hseg_c : Continuous (fun t : ℝ => (1 - t) • u + t • v) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hinv_c : ContinuousOn (fun t : ℝ => (‖(1 - t) • u + t • v‖⁻¹ : ℝ)) (Icc 0 1) :=
      (continuous_norm.comp hseg_c).continuousOn.inv₀
        (fun t ht => norm_ne_zero_iff.mpr (hseg_ne t ht))
    exact hinv_c.smul hseg_c.continuousOn
  have hγ_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ = 1 := fun t ht => by
    dsimp only [γ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hseg_ne t ht))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hseg_ne t ht))]
  -- Step 3: The image of `t ↦ k * ‖At (γ t)‖` on `[0, 1]` contains an interval `[r₁, r₂]`!
  let ρ : ℝ → ℝ := fun t => k * ‖At (γ t)‖
  have hρ_cont : ContinuousOn ρ (Icc 0 1) :=
    continuousOn_const.mul (continuous_norm.continuousOn.comp (At.continuous.continuousOn.comp
      hγ_cont (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _))
  have hρ0 : ρ 0 = k * ‖At u‖ := by simp [ρ, γ, hu]
  have hρ1 : ρ 1 = k * ‖At v‖ := by simp [ρ, γ, hv]
  have hρ_ne : ρ 0 ≠ ρ 1 := by
    rw [hρ0, hρ1]
    exact fun h => hnonsph (mul_left_cancel₀ hk.ne' h)
  -- Define the entire 1D profile `F : ℂ → ℂ` and show it vanishes between `ρ 0` and `ρ 1`!
  let e0 : Rd d := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, by omega⟩
  let F : ℂ → ℂ := fun z =>
    ∫ x in closedBall (0 : Rd d) 1, Complex.exp (-Complex.I * z * ((⟪x, e0⟫_ℝ : ℝ) : ℂ))
  have hF_real : ∀ r : ℝ, 0 ≤ r → F (r : ℂ) = domainFourier (closedBall (0 : Rd d) 1) (r • e0) :=
    fun r _ => by
      dsimp only [F, domainFourier]
      refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
      rw [inner_smul_right]
      congr 1; push_cast; ring
  have hF_zero_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (ρ t : ℂ) = 0 := fun t ht => by
    have hρ_nn : 0 ≤ ρ t := mul_nonneg hk.le (norm_nonneg _)
    rw [hF_real (ρ t) hρ_nn]
    have hrad := ballND_domainFourier_radial (by omega)
      (η₁ := ρ t • e0) (η₂ := At (k • γ t)) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ_nn, he0, mul_one,
          map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hk])
    rw [hrad]
    exact hball0 (k • γ t)
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, hγ_unit t ht, mul_one])
  -- Pick `r₁ < r₂` inside `ρ '' [0, 1]`:
  have hinterval : ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ ∀ r ∈ Set.Icc r₁ r₂, F (r : ℂ) = 0 := by
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · refine ⟨ρ 0, ρ 1, hlt, fun r hr => ?_⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hρ_cont hr
      exact hF_zero_on t ht
    · refine ⟨ρ 1, ρ 0, hgt, fun r hr => ?_⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' zero_le_one hρ_cont hr
      exact hF_zero_on t ht
  obtain ⟨r₁, r₂, hr₁₂, hF_Icc⟩ := hinterval
  -- Step 4: By the Identity Theorem on `ℂ`, `F ≡ 0`!
  have hF_diff : Differentiable ℂ F := differentiable_ballND_profile (d := d) (by omega)
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hF_diff
  let z₀ : ℂ := ((r₁ + r₂) / 2 : ℝ)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, hz₀V, hVU⟩ := hU
    obtain ⟨ε, hε_pos, hballV⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀V
    let δ : ℝ := min (ε / 2) ((r₂ - r₁) / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by linarith)
    have hδ_le : δ ≤ (r₂ - r₁) / 4 := min_le_right _ _
    let r : ℝ := (r₁ + r₂) / 2 + δ
    refine ⟨(r : ℂ), hVU ⟨hballV ?_, ?_⟩, hF_Icc r
      ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (r : ℂ) - z₀ = (δ : ℂ) := by dsimp only [r, z₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    · intro heq
      have hsub : (r : ℂ) - z₀ = (δ : ℂ) := by dsimp only [r, z₀]; push_cast; ring
      rw [heq, sub_self] at hsub
      exact hδ_pos.ne' (Complex.ofReal_eq_zero.mp hsub.symm)
  have hF_all0 := hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z₀) hfreq
  -- Step 5: Evaluate at `z = 0` to get `Vol(B_1) = 0`, contradicting `Vol(B_1) > 0`!
  have hF0 : F 0 = 0 := hF_all0 (Set.mem_univ 0)
  have hF0_vol : F 0 = ((volume.real (closedBall (0 : Rd d) 1) : ℝ) : ℂ) := by
    simp [F, Complex.real_smul]
  rw [hF0_vol, Complex.ofReal_eq_zero] at hF0
  have hvol_pos : 0 < volume.real (closedBall (0 : Rd d) 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : Rd d) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  exact hvol_pos.ne' hF0

end EllipsoidRigidity

/-! ## Section 5: Zalcman's Explicit 3D Two-Ball `{B_R, B_{2R}}` Pompeiu Theorem -/

section ZalcmanTwoBallPompeiu

/-- **Zalcman's 3D Two-Ball Algebraic Disjointness (`∀ R > 0, ζ ≠ 0`):**
no nonzero frequency `ζ ∈ ℝ³` is simultaneously a zero of `domainFourier (closedBall 0 R)` and
`domainFourier (closedBall 0 (2 * R))`! (Because `sin t = t cos t ∧ sin(2t) = 2t cos(2t)` implies
`1 = 1 - t²`, impossible for `t > 0`.) -/
theorem two_ball_no_common_zero_sphere_3D {R : ℝ} (hR : 0 < R) {ζ : R3} (hζ : ζ ≠ 0) :
    domainFourier (closedBall (0 : R3) R) ζ ≠ 0 ∨
      domainFourier (closedBall (0 : R3) (2 * R)) ζ ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  rw [ball3D_domainFourier_eq hR hζ, Complex.ofReal_eq_zero] at h1
  rw [ball3D_domainFourier_eq (mul_pos two_pos hR) hζ, Complex.ofReal_eq_zero] at h2
  have hpref : 4 * π / ‖ζ‖ ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr hζ))
  have hs1 : Real.sin (‖ζ‖ * R) = (‖ζ‖ * R) * Real.cos (‖ζ‖ * R) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpref)
  have hs2 : Real.sin (2 * (‖ζ‖ * R)) = (2 * (‖ζ‖ * R)) * Real.cos (2 * (‖ζ‖ * R)) := by
    have h := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hpref)
    have hmul : ‖ζ‖ * (2 * R) = 2 * (‖ζ‖ * R) := by ring
    rwa [hmul] at h
  set t : ℝ := ‖ζ‖ * R
  have ht_pos : 0 < t := mul_pos (norm_pos_iff.mpr hζ) hR
  have hcos_ne : Real.cos t ≠ 0 := by
    intro hcos0
    have hsin0 : Real.sin t = 0 := by rw [hs1, hcos0, mul_zero]
    have hsq := Real.sin_sq_add_cos_sq t
    rw [hsin0, hcos0] at hsq
    norm_num at hsq
  rw [Real.sin_two_mul, Real.cos_two_mul', hs1] at hs2
  have hkill : 2 * t ^ 3 * Real.cos t ^ 2 = 0 := by linarith
  have hpos : 0 < 2 * t ^ 3 * Real.cos t ^ 2 :=
    mul_pos (mul_pos two_pos (pow_pos ht_pos 3)) (sq_pos_of_ne_zero hcos_ne)
  exact hpos.ne' hkill

/-- Helper: Fourier transform of the ball-average convolution `a ↦ ∫_{x ∈ closedBall a R} f x`
equals `𝓕 f ξ * domainFourier (closedBall 0 R) ((2 * π) • ξ)`. -/
private lemma fourier_ballAvg_eq {R : ℝ} (hR : 0 < R) {f : R3 → ℂ} (hf : Integrable f volume)
    (ξ : R3) :
    ∫ a : R3, Complex.exp (((-2 * π * ⟪a, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (∫ x in closedBall a R, f x) =
      𝓕 f ξ * domainFourier (closedBall (0 : R3) R) ((2 * π : ℝ) • ξ) := by
  have _ := hR
  -- Replace `f` by its `StronglyMeasurable` a.e.-equal representative `g`:
  let g : R3 → ℂ := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g volume := hf.congr hfg
  have hball_congr : ∀ a : R3, ∫ x in closedBall a R, f x = ∫ x in closedBall a R, g x :=
    fun a => integral_congr_ae (ae_restrict_of_ae hfg)
  have hF_congr : 𝓕 f ξ = 𝓕 g ξ := by
    simp only [Real.fourier_eq']
    exact integral_congr_ae (hfg.mono fun x hx => by dsimp only; rw [hx])
  simp_rw [hball_congr, hF_congr]
  -- Rewrite `∫ x in closedBall a R, g x = ∫ y in closedBall 0 R, g (a - y)` via `y = a - x`:
  have hshift : ∀ a : R3, ∫ x in closedBall a R, g x = ∫ y in closedBall (0 : R3) R, g (a - y) :=
    fun a => by
      let T : R3 ≃ᵐ R3 := (MeasurableEquiv.neg R3).trans (MeasurableEquiv.addLeft a)
      have hT_apply : ∀ y : R3, T y = a - y := fun y => by
        change a + (-y) = a - y
        rw [sub_eq_add_neg]
      have hT_mp : MeasurePreserving T volume volume :=
        (Measure.measurePreserving_neg volume).trans (measurePreserving_add_left volume a)
      have himg : T '' closedBall (0 : R3) R = closedBall a R := by
        ext x
        simp only [Set.mem_image, hT_apply, mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa [dist_eq_norm] using hy
        · intro hx
          refine ⟨a - x, ?_, sub_sub_cancel a x⟩
          simpa [dist_eq_norm, norm_sub_rev] using hx
      rw [← himg, hT_mp.setIntegral_image_emb T.measurableEmbedding g (closedBall 0 R)]
      refine setIntegral_congr_fun measurableSet_closedBall fun y _ => by rw [hT_apply]
  simp_rw [hshift]
  -- Swap `a` and `y` integrals via Fubini on `volume.prod (volume.restrict (closedBall 0 R))`:
  let μB : Measure R3 := volume.restrict (closedBall (0 : R3) R)
  have : IsFiniteMeasure μB :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hprod_int : Integrable (fun p : R3 × R3 =>
      Complex.exp (((-2 * π * ⟪p.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g (p.1 - p.2))
      (volume.prod μB) := by
    have hcont_phase : Continuous (fun p : R3 × R3 =>
        Complex.exp (((-2 * π * ⟪p.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.inner continuous_const))).mul continuous_const)
    have hg_sub : Integrable (fun p : R3 × R3 => g (p.1 - p.2)) (volume.prod μB) := by
      have hmeas : AEStronglyMeasurable (fun p : R3 × R3 => g (p.1 - p.2)) (volume.prod μB) :=
        (hg_sm.comp_measurable (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      have hton : ∫⁻ p : R3 × R3, ‖g (p.1 - p.2)‖ₑ ∂(volume.prod μB) < ⊤ := by
        rw [lintegral_prod_symm _ hmeas.eNorm]
        have hinner : ∀ y : R3, ∫⁻ a : R3, ‖g (a - y)‖ₑ = ∫⁻ x : R3, ‖g x‖ₑ := fun y =>
          (measurePreserving_sub_right volume y).lintegral_comp_emb
            (MeasurableEquiv.subRight y).measurableEmbedding (fun x => ‖g x‖ₑ)
        simp_rw [hinner, lintegral_const]
        exact ENNReal.mul_lt_top hg_int.2 (measure_lt_top μB _)
      exact ⟨hmeas, hton⟩
    exact hg_sub.norm.mono'
      (hcont_phase.aestronglyMeasurable.mul hg_sub.aestronglyMeasurable)
      (Eventually.of_forall fun p => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hpull : ∫ a : R3, Complex.exp (((-2 * π * ⟪a, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      (∫ y : R3, g (a - y) ∂μB) =
      ∫ a : R3, ∫ y : R3, Complex.exp (((-2 * π * ⟪a, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g (a - y)
        ∂μB :=
    integral_congr_ae (Eventually.of_forall fun a => (integral_const_mul _ _).symm)
  rw [hpull, integral_integral_swap hprod_int]
  -- Shift `a = x + y` inside the `a`-integral!
  have hinner_eq : ∀ y : R3,
      ∫ a : R3, Complex.exp (((-2 * π * ⟪a, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g (a - y) =
        Complex.exp (-Complex.I * ((⟪y, (2 * π : ℝ) • ξ⟫_ℝ : ℝ) : ℂ)) * 𝓕 g ξ := fun y => by
    have hcomp := (measurePreserving_add_right volume y).integral_comp
      (MeasurableEquiv.addRight y).measurableEmbedding
      (fun a : R3 => Complex.exp (((-2 * π * ⟪a, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g (a - y))
    rw [← hcomp, Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [add_sub_cancel_right, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_add_left, inner_smul_right]
    push_cast; ring
  simp_rw [hinner_eq]
  rw [integral_mul_const, mul_comm]
  rfl

/-- **Zalcman's 3D Two-Ball `{B_R, B_{2R}}` Pompeiu Uniqueness Theorem (`∀ R > 0`):**
even though ONE 3D ball `B_R` fails the Pompeiu property (`ball3D_not_hasPompeiuProperty`),
the TWO-BALL family `{B_R, B_{2R}}` HAS the Pompeiu property for ALL `L¹` functions:
if `f ∈ L¹(ℝ³)` satisfies
`∀ a : R3, (∫ x in closedBall a R, f x = 0) ∧ (∫ x in closedBall a (2 * R), f x = 0)`,
then:
1. `𝓕 f = 0` identically on `ℝ³`;
2. if `Continuous f`, then `f = 0` everywhere on `ℝ³`;
3. if `MemLp f 2 volume`, then `f =ᵐ[volume] 0`! -/
theorem two_ball_pompeiu_uniqueness_3D {R : ℝ} (hR : 0 < R) {f : R3 → ℂ}
    (hf : Integrable f volume)
    (hB1 : ∀ a : R3, ∫ x in closedBall a R, f x = 0)
    (hB2 : ∀ a : R3, ∫ x in closedBall a (2 * R), f x = 0) :
    (𝓕 f = 0) ∧
    (Continuous f → f = 0) ∧
    (MemLp f 2 volume → f =ᵐ[volume] 0) := by
  have hFf_ne0 : ∀ ξ : R3, ξ ≠ 0 → 𝓕 f ξ = 0 := fun ξ hξ => by
    have h1 := fourier_ballAvg_eq hR hf ξ
    have h2 := fourier_ballAvg_eq (mul_pos two_pos hR) hf ξ
    simp_rw [hB1, mul_zero, integral_zero] at h1
    simp_rw [hB2, mul_zero, integral_zero] at h2
    have h2πξ : (2 * π : ℝ) • ξ ≠ 0 :=
      smul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
    rcases two_ball_no_common_zero_sphere_3D hR h2πξ with hne1 | hne2
    · exact (mul_eq_zero.mp h1.symm).resolve_right hne1
    · exact (mul_eq_zero.mp h2.symm).resolve_right hne2
  have hFf0 : 𝓕 f = 0 := by
    have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar continuous_inner hf
    ext ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have htend : Tendsto (fun n : ℕ => 𝓕 f (((1 / ((n : ℝ) + 1)) : ℝ) •
          EuclideanSpace.basisFun (Fin 3) ℝ 0)) atTop (𝓝 (𝓕 f 0)) := by
        have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1)) : ℝ) •
            EuclideanSpace.basisFun (Fin 3) ℝ 0) atTop (𝓝 (0 : R3)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
            (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        exact hcont.continuousAt.tendsto.comp hseq
      have hconst0 : (fun n : ℕ => 𝓕 f (((1 / ((n : ℝ) + 1)) : ℝ) •
          EuclideanSpace.basisFun (Fin 3) ℝ 0)) = fun _ => 0 := by
        funext n
        apply hFf_ne0
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact smul_ne_zero hpos.ne'
          (norm_ne_zero_iff.mp (by
            rw [(EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0]; norm_num))
      rw [hconst0] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    · exact hFf_ne0 ξ hξ
  refine ⟨hFf0, fun hf_cont => ?_, fun hf2 => ?_⟩
  · have hFf_int : Integrable (𝓕 f) volume := by rw [hFf0]; exact integrable_zero _ _ _
    have hinv := hf_cont.fourierInv_fourier_eq hf hFf_int
    rw [hFf0] at hinv
    have h0 : 𝓕⁻ (0 : R3 → ℂ) = 0 := by
      ext x; simp [Real.fourierInv_eq']
    exact hinv.symm.trans h0
  · have hnorm0 : ∫ x : R3, ‖f x‖ ^ 2 = 0 := by
      rw [← integral_norm_sq_fourier_eq hf hf2, hFf0]
      simp
    have hae_sq : (fun x : R3 => ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf2.norm.integrable_sq).mp hnorm0
    filter_upwards [hae_sq] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Helper: elementary quantitative lower bound on the radial Bessel-profile pair
`ψ(t) = sin t - t cos t` and `ψ(2t)` for EVERY `t > 0`:
`t³ / (12 (1 + t²)) ≤ max |ψ(t)| |ψ(2t)|`. -/
private lemma two_ball_radial_profile_lower_bound {t : ℝ} (ht : 0 < t) :
    t ^ 3 / (12 * (1 + t ^ 2)) ≤
      max |Real.sin t - t * Real.cos t| |Real.sin (2 * t) - 2 * t * Real.cos (2 * t)| := by
  let ψ : ℝ → ℝ := fun r => Real.sin r - r * Real.cos r
  have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (r * Real.sin r) r := fun r => by
    have h1 := Real.hasDerivAt_sin r
    have h2 := (hasDerivAt_id r).mul (Real.hasDerivAt_cos r)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id]
    ring
  have hsin_half : ∀ s ∈ Set.Icc (0 : ℝ) 1, s / 2 ≤ Real.sin s := by
    let f : ℝ → ℝ := fun s => Real.sin s - s / 2
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (Real.cos s - 1 / 2) s := fun s =>
      (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).div_const 2)
    have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
      rw [(hf_deriv s).deriv]
      have hpi3 : (1 : ℝ) < π / 3 := by linarith [Real.pi_gt_three]
      have hsIcc : s ∈ Set.Icc (0 : ℝ) π := ⟨hs'.1, by linarith [hs'.2, Real.pi_gt_three]⟩
      have hpi3Icc : π / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hcos : Real.cos (π / 3) ≤ Real.cos s :=
        Real.strictAntiOn_cos.antitoneOn hsIcc hpi3Icc (by linarith [hs'.2])
      rw [Real.cos_pi_div_three] at hcos
      linarith
    intro s hs
    have h0 : f 0 ≤ f s := hf_mono (Set.left_mem_Icc.mpr zero_le_one) hs hs.1
    dsimp only [f] at h0
    simp only [Real.sin_zero, zero_div, sub_zero] at h0
    linarith
  have hψ_small : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ^ 3 / 6 ≤ ψ s := by
    let h : ℝ → ℝ := fun s => ψ s - s ^ 3 / 6
    have hh_deriv : ∀ s : ℝ, HasDerivAt h (s * Real.sin s - s ^ 2 / 2) s := fun s => by
      have hd := (hψ_deriv s).sub ((hasDerivAt_pow 3 s).div_const 6)
      refine hd.congr_deriv ?_
      ring
    have hh_mono : MonotoneOn h (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s _ => (hh_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hh_deriv s).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
      rw [(hh_deriv s).deriv]
      have hsh := hsin_half s hs'
      nlinarith [hs'.1]
    intro s hs
    have h0 : h 0 ≤ h s := hh_mono (Set.left_mem_Icc.mpr zero_le_one) hs hs.1
    dsimp only [h, ψ] at h0
    simp only [Real.sin_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h0
    linarith
  have hψ_mid : ∀ s ∈ Set.Icc (1 : ℝ) 2, 1 / 6 ≤ ψ s := by
    have hψ_mono : MonotoneOn ψ (Set.Icc 1 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
        (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs' : s ∈ Set.Icc (1 : ℝ) 2 := interior_subset hs
      rw [(hψ_deriv s).deriv]
      have hsin_nn : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs'.1])
          (by linarith [hs'.2, Real.pi_gt_three])
      nlinarith [hs'.1]
    intro s hs
    have h1 : 1 / 6 ≤ ψ 1 := by simpa using hψ_small 1 (Set.right_mem_Icc.mpr zero_le_one)
    exact le_trans h1 (hψ_mono (Set.left_mem_Icc.mpr (by norm_num)) hs hs.1)
  have hden_pos : 0 < 12 * (1 + t ^ 2) := by positivity
  by_cases ht1 : t ≤ 1
  · have hψt : t ^ 3 / 6 ≤ ψ t := hψ_small t ⟨ht.le, ht1⟩
    have hle : t ^ 3 / (12 * (1 + t ^ 2)) ≤ t ^ 3 / 6 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith [pow_nonneg ht.le 3, sq_nonneg t]
    exact le_trans hle (le_trans hψt (le_trans (le_abs_self _) (le_max_left _ _)))
  · push Not at ht1
    by_cases ht2 : t ≤ 2
    · have hψt : 1 / 6 ≤ ψ t := hψ_mid t ⟨ht1.le, ht2⟩
      have hle : t ^ 3 / (12 * (1 + t ^ 2)) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        nlinarith [sq_nonneg t]
      exact le_trans hle (le_trans hψt (le_trans (le_abs_self _) (le_max_left _ _)))
    · push Not at ht2
      have hle_t12 : t ^ 3 / (12 * (1 + t ^ 2)) ≤ t / 12 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        nlinarith [ht]
      by_cases hsin : (1 / 2 : ℝ) ≤ Real.sin t ^ 2
      · have hid : ψ (2 * t) - 2 * Real.cos t * ψ t = 2 * t * Real.sin t ^ 2 := by
          dsimp only [ψ]
          rw [Real.sin_two_mul, Real.cos_two_mul]
          linear_combination -2 * t * Real.sin_sq_add_cos_sq t
        have htri : 2 * t * Real.sin t ^ 2 ≤ |ψ (2 * t)| + 2 * |ψ t| := by
          have hnn : 0 ≤ 2 * t * Real.sin t ^ 2 := by positivity
          calc 2 * t * Real.sin t ^ 2 = |2 * t * Real.sin t ^ 2| := (abs_of_nonneg hnn).symm
            _ = |ψ (2 * t) - 2 * Real.cos t * ψ t| := by rw [hid]
            _ ≤ |ψ (2 * t)| + |2 * Real.cos t * ψ t| := abs_sub _ _
            _ = |ψ (2 * t)| + 2 * |Real.cos t| * |ψ t| := by
                have h2abs : |(2 : ℝ)| = 2 := by norm_num
                rw [abs_mul (2 * Real.cos t), abs_mul 2, h2abs]
            _ ≤ |ψ (2 * t)| + 2 * 1 * |ψ t| := by
                gcongr; exact Real.abs_cos_le_one t
            _ = |ψ (2 * t)| + 2 * |ψ t| := by ring
        have hmax : t / 3 ≤ max |ψ t| |ψ (2 * t)| := by
          have hm1 : |ψ t| ≤ max |ψ t| |ψ (2 * t)| := le_max_left _ _
          have hm2 : |ψ (2 * t)| ≤ max |ψ t| |ψ (2 * t)| := le_max_right _ _
          nlinarith
        exact le_trans hle_t12 (le_trans (by linarith) hmax)
      · push Not at hsin
        have hcos_gt : (2 / 3 : ℝ) < |Real.cos t| := by
          have hsq : (2 / 3 : ℝ) ^ 2 < |Real.cos t| ^ 2 := by
            rw [sq_abs]
            nlinarith [Real.sin_sq_add_cos_sq t]
          nlinarith [abs_nonneg (Real.cos t)]
        have hsin_lt : |Real.sin t| < 3 / 4 := by
          have hsq : |Real.sin t| ^ 2 < (3 / 4 : ℝ) ^ 2 := by
            rw [sq_abs]; linarith
          nlinarith [abs_nonneg (Real.sin t)]
        have hrev : t * |Real.cos t| - |Real.sin t| ≤ |ψ t| := by
          have h1 : |t * Real.cos t| - |Real.sin t| ≤ |t * Real.cos t - Real.sin t| :=
            abs_sub_abs_le_abs_sub _ _
          rw [abs_mul, abs_of_pos ht, abs_sub_comm] at h1
          exact h1
        have hψ_lb : t / 4 ≤ |ψ t| := by nlinarith
        exact le_trans hle_t12 (le_trans (by linarith) (le_trans hψ_lb (le_max_left _ _)))

/-- **Explicit Quantitative Two-Ball Lower Bound on ALL Frequencies `ζ ∈ ℝ³` (`∀ R > 0`):**
$$\frac{\pi R^3}{3(1 + R^2 \|\zeta\|^2)}
  \le \max\!\bigl(\|\widehat{\mathbf{1}_{B_R}}(\zeta)\|,\;
                  \|\widehat{\mathbf{1}_{B_{2R}}}(\zeta)\|\bigr).$$ -/
theorem two_ball_quantitative_lower_bound_3D {R : ℝ} (hR : 0 < R) (ζ : R3) :
    π * R ^ 3 / (3 * (1 + R ^ 2 * ‖ζ‖ ^ 2)) ≤
      max ‖domainFourier (closedBall (0 : R3) R) ζ‖
          ‖domainFourier (closedBall (0 : R3) (2 * R)) ζ‖ := by
  have hne_case : ∀ η : R3, η ≠ 0 →
      π * R ^ 3 / (3 * (1 + R ^ 2 * ‖η‖ ^ 2)) ≤
        max ‖domainFourier (closedBall (0 : R3) R) η‖
            ‖domainFourier (closedBall (0 : R3) (2 * R)) η‖ := fun η hη => by
    have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have ht_pos : 0 < ‖η‖ * R := mul_pos hη_pos hR
    rw [ball3D_domainFourier_eq hR hη, ball3D_domainFourier_eq (mul_pos two_pos hR) hη]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hpref_pos : 0 < 4 * π / ‖η‖ ^ 3 := by positivity
    rw [abs_of_pos hpref_pos, ← mul_max_of_nonneg _ _ hpref_pos.le]
    have h2mul : ‖η‖ * (2 * R) = 2 * (‖η‖ * R) := by ring
    rw [h2mul]
    have hrad := two_ball_radial_profile_lower_bound ht_pos
    have hmul := mul_le_mul_of_nonneg_left hrad hpref_pos.le
    refine le_trans ?_ hmul
    have hden1 : (3 * (1 + R ^ 2 * ‖η‖ ^ 2) : ℝ) ≠ 0 := by positivity
    have hden2 : (‖η‖ ^ 3 : ℝ) ≠ 0 := pow_ne_zero 3 hη_pos.ne'
    have hden3 : (12 * (1 + (‖η‖ * R) ^ 2) : ℝ) ≠ 0 := by positivity
    have heq : π * R ^ 3 / (3 * (1 + R ^ 2 * ‖η‖ ^ 2)) =
        4 * π / ‖η‖ ^ 3 * ((‖η‖ * R) ^ 3 / (12 * (1 + (‖η‖ * R) ^ 2))) := by
      field_simp [hden1, hden2, hden3]
      ring
    exact le_of_eq heq
  by_cases hζ : ζ = 0
  · subst hζ
    have hcont_df : ∀ r : ℝ, 0 < r →
        Continuous (fun η : R3 => domainFourier (closedBall (0 : R3) r) η) := fun r _ => by
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
        (fun η => (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const)))).aestronglyMeasurable)
        (fun η => Eventually.of_forall fun x => ?_)
        (integrableOn_const measure_closedBall_lt_top.ne)
        (Eventually.of_forall fun x => Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id))))
      have heq : -Complex.I * ((⟪x, η⟫_ℝ : ℝ) : ℂ) = (((-⟪x, η⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    let e0 : R3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
    have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    let seq : ℕ → R3 := fun n => ((1 / ((n : ℝ) + 1) : ℝ)) • e0
    have hseq : Tendsto seq atTop (𝓝 (0 : R3)) := by
      simpa [seq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e0
    have hcont_lhs : Continuous (fun η : R3 => π * R ^ 3 / (3 * (1 + R ^ 2 * ‖η‖ ^ 2))) :=
      continuous_const.div
        (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))))
        (fun η => by positivity)
    have hcont_rhs : Continuous (fun η : R3 =>
        max ‖domainFourier (closedBall (0 : R3) R) η‖
            ‖domainFourier (closedBall (0 : R3) (2 * R)) η‖) :=
      (continuous_norm.comp (hcont_df R hR)).max
        (continuous_norm.comp (hcont_df (2 * R) (mul_pos two_pos hR)))
    exact le_of_tendsto_of_tendsto (hcont_lhs.continuousAt.tendsto.comp hseq)
      (hcont_rhs.continuousAt.tendsto.comp hseq) (Eventually.of_forall fun n => by
        apply hne_case
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact smul_ne_zero hpos.ne' (norm_ne_zero_iff.mp (by rw [he0]; norm_num)))
  · exact hne_case ζ hζ

/-- **Explicit Compactness-Free Quantitative Stability for Zalcman's 3D Two-Ball Pompeiu Problem:**
for EVERY `R > 0` and EVERY `f ∈ L¹(ℝ³)`, letting `B₁(a) = ∫_{B_R(a)} f` and
`B₂(a) = ∫_{B_{2R}(a)} f`:
1. **Pointwise Explicit Frequency Stability (`∀ ξ ∈ ℝ³`):**
   $$\|\widehat{f}(\xi)\| \le \frac{3(1 + 4\pi^2 R^2 \|\xi\|^2)}{\pi R^3}
     \max\!\bigl(\|\widehat{B_1}(\xi)\|,\; \|\widehat{B_2}(\xi)\|\bigr).$$
2. **Global Explicit `H² → L²` Plancherel Stability:** if `f ∈ L¹ ∩ L²(ℝ³)` and the weighted
   data energy is integrable, then
   $$\int_{\mathbb{R}^3} \|f(x)\|^2\,dx \le \frac{9}{\pi^2 R^6}
     \int_{\mathbb{R}^3} (1 + 4\pi^2 R^2 \|\xi\|^2)^2
       \bigl(\|\widehat{B_1}(\xi)\|^2 + \|\widehat{B_2}(\xi)\|^2\bigr)\,d\xi.$$ -/
theorem two_ball_pompeiu_stability_3D {R : ℝ} (hR : 0 < R) {f : R3 → ℂ}
    (hf : Integrable f volume) :
    let B₁ : R3 → ℂ := fun a => ∫ x in closedBall a R, f x
    let B₂ : R3 → ℂ := fun a => ∫ x in closedBall a (2 * R), f x
    (∀ ξ : R3,
      ‖𝓕 f ξ‖ ≤ (3 * (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) / (π * R ^ 3)) *
        max ‖𝓕 B₁ ξ‖ ‖𝓕 B₂ ξ‖) ∧
    (MemLp f 2 volume →
      Integrable (fun ξ : R3 =>
        (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) ^ 2 * (‖𝓕 B₁ ξ‖ ^ 2 + ‖𝓕 B₂ ξ‖ ^ 2)) volume →
      ∫ x : R3, ‖f x‖ ^ 2 ≤ (9 / (π ^ 2 * R ^ 6)) *
        ∫ ξ : R3, (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) ^ 2 *
          (‖𝓕 B₁ ξ‖ ^ 2 + ‖𝓕 B₂ ξ‖ ^ 2)) := by
  intro B₁ B₂
  have hpt : ∀ ξ : R3,
      ‖𝓕 f ξ‖ ≤ (3 * (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) / (π * R ^ 3)) *
        max ‖𝓕 B₁ ξ‖ ‖𝓕 B₂ ξ‖ := fun ξ => by
    have h1 : 𝓕 B₁ ξ = 𝓕 f ξ * domainFourier (closedBall (0 : R3) R) ((2 * π : ℝ) • ξ) := by
      rw [Real.fourier_eq']
      simp_rw [smul_eq_mul]
      exact fourier_ballAvg_eq hR hf ξ
    have h2 : 𝓕 B₂ ξ =
        𝓕 f ξ * domainFourier (closedBall (0 : R3) (2 * R)) ((2 * π : ℝ) • ξ) := by
      rw [Real.fourier_eq']
      simp_rw [smul_eq_mul]
      exact fourier_ballAvg_eq (mul_pos two_pos hR) hf ξ
    have hmax_eq : max ‖𝓕 B₁ ξ‖ ‖𝓕 B₂ ξ‖ =
        ‖𝓕 f ξ‖ * max ‖domainFourier (closedBall (0 : R3) R) ((2 * π : ℝ) • ξ)‖
                      ‖domainFourier (closedBall (0 : R3) (2 * R)) ((2 * π : ℝ) • ξ)‖ := by
      rw [h1, h2, norm_mul, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg _)]
    have hlb := two_ball_quantitative_lower_bound_3D hR ((2 * π : ℝ) • ξ)
    have hnorm2 : ‖(2 * π : ℝ) • ξ‖ ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      ring
    rw [hnorm2] at hlb
    have hmul : (π * R ^ 3 / (3 * (1 + R ^ 2 * (4 * π ^ 2 * ‖ξ‖ ^ 2)))) * ‖𝓕 f ξ‖ ≤
        max ‖𝓕 B₁ ξ‖ ‖𝓕 B₂ ξ‖ := by
      rw [hmax_eq, mul_comm ‖𝓕 f ξ‖]
      exact mul_le_mul_of_nonneg_right hlb (norm_nonneg _)
    have hc_pos : 0 < 3 * (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) / (π * R ^ 3) := by positivity
    have hprod := mul_le_mul_of_nonneg_left hmul hc_pos.le
    refine le_trans ?_ hprod
    have hpiR : (π * R ^ 3 : ℝ) ≠ 0 := by positivity
    have hden : (3 * (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) : ℝ) ≠ 0 := by positivity
    have h1eq : (3 * (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) / (π * R ^ 3)) *
        (π * R ^ 3 / (3 * (1 + R ^ 2 * (4 * π ^ 2 * ‖ξ‖ ^ 2)))) = 1 := by
      have harg : R ^ 2 * (4 * π ^ 2 * ‖ξ‖ ^ 2) = 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2 := by ring
      rw [harg]
      field_simp [hpiR, hden]
    rw [← mul_assoc, h1eq, one_mul]
  refine ⟨hpt, fun hf2 hdata_int => ?_⟩
  rw [← integral_norm_sq_fourier_eq hf hf2, ← integral_const_mul]
  have hFf_int_sq : Integrable (fun ξ : R3 => ‖𝓕 f ξ‖ ^ 2) volume :=
    (memLp_two_fourier hf hf2).norm.integrable_sq
  refine integral_mono hFf_int_sq (hdata_int.const_mul (9 / (π ^ 2 * R ^ 6))) fun ξ => ?_
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpt ξ) 2
  have hmax_sq : (max ‖𝓕 B₁ ξ‖ ‖𝓕 B₂ ξ‖) ^ 2 ≤ ‖𝓕 B₁ ξ‖ ^ 2 + ‖𝓕 B₂ ξ‖ ^ 2 := by
    rcases le_total ‖𝓕 B₁ ξ‖ ‖𝓕 B₂ ξ‖ with hle | hle
    · rw [max_eq_right hle]; nlinarith [sq_nonneg ‖𝓕 B₁ ξ‖]
    · rw [max_eq_left hle]; nlinarith [sq_nonneg ‖𝓕 B₂ ξ‖]
  have hcoeff_nn : 0 ≤ (3 * (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) / (π * R ^ 3)) ^ 2 := sq_nonneg _
  calc ‖𝓕 f ξ‖ ^ 2
      ≤ (3 * (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) / (π * R ^ 3)) ^ 2 *
          (max ‖𝓕 B₁ ξ‖ ‖𝓕 B₂ ξ‖) ^ 2 := by
            simpa [mul_pow] using hsq
    _ ≤ (3 * (1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) / (π * R ^ 3)) ^ 2 *
          (‖𝓕 B₁ ξ‖ ^ 2 + ‖𝓕 B₂ ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmax_sq hcoeff_nn
    _ = 9 / (π ^ 2 * R ^ 6) *
          ((1 + 4 * π ^ 2 * R ^ 2 * ‖ξ‖ ^ 2) ^ 2 * (‖𝓕 B₁ ξ‖ ^ 2 + ‖𝓕 B₂ ξ‖ ^ 2)) := by
        ring

end ZalcmanTwoBallPompeiu

/-! ## Section 6: Unified Master Capstone -/

section Capstone

/-- **Schiffer's Conjecture and the Pompeiu Problem Master Capstone (`AH47`):**
bundles all five pillars in one standard-axiom theorem:
1. **3D Ball Counterexample & Explicit Radial Eigenfunctions:** every 3D ball `B_R` fails the
   Pompeiu property with infinitely many Schiffer zero-spheres `t_n / R` (`sin t_n = t_n cos t_n`)
   AND explicit non-constant spherical-Bessel Neumann eigenfunctions `ballSchifferEigenfunc (t_n/R)`
   solving `(Δ + (t_n/R)²) u = 0` on `ℝ³ \ {0}`, `u|_{∂B_R} = cos t_n`, `∂_ν u|_{∂B_R} = 0`;
2. **All-Dimension Cuboid Rigidity (`∀ d ≥ 2`):** NO cuboid `rectBox a` in `ℝᵈ` (`d ≥ 2`) has ANY
   Schiffer zero-sphere (`∀ k > 0`);
3. **All-Dimension Box Schiffer PDE Non-Existence (`∀ d ≥ 2`):** NO box `boxSetND b L` in `ℝᵈ`
   (`d ≥ 2`) admits ANY `C²` Schiffer overdetermined Neumann eigenfunction (`c ≠ 0, k > 0`);
4. **All-Dimension Non-Spherical Ellipsoid Rigidity (`∀ d ≥ 2`):** NO non-spherical ellipsoid
   `A '' closedBall 0 1` in `ℝᵈ` (`d ≥ 2`) has ANY Schiffer zero-sphere (`∀ k > 0`);
5. **Zalcman 3D Two-Ball `{B_R, B_{2R}}` Pompeiu Uniqueness:** every continuous `L¹` function on
   `ℝ³` with zero integrals over all translates of `B_R` and `B_{2R}` vanishes identically! -/
theorem schiffer_pompeiu_problem_capstone :
    (∀ R : ℝ, 0 < R →
      ¬ HasPompeiuProperty (closedBall (0 : R3) R) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ t ∈ Set.Ioo ((n : ℝ) * π) ((n : ℝ) * π + π / 2),
          HasSchifferZeroSphere (closedBall (0 : R3) R) (t / R) ∧
          (∀ x : R3, x ≠ 0 →
            Δ (ballSchifferEigenfunc (t / R)) x + (((t / R : ℝ) : ℂ) ^ 2) *
              ballSchifferEigenfunc (t / R) x = 0) ∧
          (∀ x : R3, ‖x‖ = R → ballSchifferEigenfunc (t / R) x = (Real.cos t : ℂ)) ∧
          (∀ x : R3, ‖x‖ = R → fderiv ℝ (ballSchifferEigenfunc (t / R)) x ((R⁻¹ : ℝ) • x) = 0)) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ (a : Fin d → ℝ), (∀ i, 0 < a i) → ∀ k : ℝ, 0 < k →
      ¬ HasSchifferZeroSphere (rectBox a) k) ∧
    (∀ (m : ℕ), 2 ≤ m + 1 → ∀ (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
      (L k : ℝ), 0 < L → 0 < k → ∀ (c : ℂ), c ≠ 0 → ∀ (u : Rd (m + 1) → ℂ),
      ContDiff ℝ 2 u →
      (∀ x ∈ boxSetND b L, Δ u x + (k : ℂ) ^ 2 * u x = 0) →
      (∀ j y, y ∈ boxCube m L →
        u (boxPoint b j (L / 2) y) = c ∧ u (boxPoint b j (-L / 2) y) = c) →
      (∀ j y, y ∈ boxCube m L →
        dirDeriv b j u (boxPoint b j (L / 2) y) = 0 ∧
          dirDeriv b j u (boxPoint b j (-L / 2) y) = 0) →
      False) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ (A : Rd d ≃L[ℝ] Rd d) (u v : Rd d),
      ‖u‖ = 1 → ‖v‖ = 1 →
      ‖ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d) u‖ ≠
        ‖ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d) v‖ →
      ∀ k : ℝ, 0 < k → ¬ HasSchifferZeroSphere (A '' closedBall (0 : Rd d) 1) k) ∧
    (∀ (R : ℝ), 0 < R → ∀ (f : R3 → ℂ), Continuous f → Integrable f volume →
      (∀ a : R3, ∫ x in closedBall a R, f x = 0) →
      (∀ a : R3, ∫ x in closedBall a (2 * R), f x = 0) →
      f = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    refine ⟨ball3D_not_hasPompeiuProperty hR, fun n hn => ?_⟩
    obtain ⟨t, ht, hroot⟩ := exists_infinite_schiffer_ball_roots n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have ht_pos : 0 < t := lt_trans (mul_pos hn_pos Real.pi_pos) ht.1
    have heig := ball3D_explicit_schiffer_neumann_eigenfunction hR ht_pos hroot
    exact ⟨t, ht, ball3D_hasSchifferZeroSphere_of_root hR ht_pos hroot,
      heig.1, heig.2.1, heig.2.2.1⟩
  · intro d hd a ha k hk
    exact rectBox_no_schiffer_zero_sphere_ND hd ha hk
  · intro m hd b L k hL hk c hc u hu hpde hdir hneu
    exact box_no_schiffer_overdetermined_eigenfunction_ND hd b hL hk hc hu hpde hdir hneu
  · intro d hd A u v hu hv hnonsph k hk
    exact ellipsoid_no_schiffer_zero_sphere_ND hd A hu hv hnonsph hk
  · intro R hR f hf_cont hf_int hB1 hB2
    exact (two_ball_pompeiu_uniqueness_3D hR hf_int hB1 hB2).2.1 hf_cont

end Capstone

end MathlibExt.Analysis.Scattering.SchifferPompeiuProblem
