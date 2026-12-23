/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import GeometricRigiditySchifferPompeiu

/-!
# Solution: Geometric Boundary Rigidity (Burago–Ivanov / Michel), Schiffer's Conjecture, and Quantitative Pompeiu Stability
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Metric Set Filter Topology Real Matrix Laplacian
open scoped BigOperators RealInnerProductSpace ENNReal Matrix MatrixOrder

namespace GeometricRigiditySchifferPompeiuChallenge

noncomputable section

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def domainFourier {d : ℕ} (Ω : Set (Rd d)) (ζ : Rd d) : ℂ :=
  ∫ x in Ω, Complex.exp (-Complex.I * ((⟪x, ζ⟫ : ℝ) : ℂ))

def HasPompeiuProperty {d : ℕ} (Ω : Set (Rd d)) : Prop :=
  ∀ f : Rd d → ℂ, Continuous f →
    (∀ (O : Rd d ≃ₗᵢ[ℝ] Rd d) (a : Rd d),
      ∫ x in (fun y => a + O y) '' Ω, f x = 0) →
    f = 0

def HasSchifferZeroSphere {d : ℕ} (Ω : Set (Rd d)) (k : ℝ) : Prop :=
  0 < k ∧ ∀ ζ : Rd d, ‖ζ‖ = k → domainFourier Ω ζ = 0

def ballSchifferEigenfunc (k : ℝ) (x : R3) : ℂ :=
  if x = 0 then 1 else ((Real.sin (k * ‖x‖) / (k * ‖x‖) : ℝ) : ℂ)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv

def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)

def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)

def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}

def dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  fderiv ℝ f x (b j)

def stdBasis3 : OrthonormalBasis (Fin 3) ℝ R3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)

def clmToMat {d : ℕ} (L : Rd d →L[ℝ] Rd d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => L (EuclideanSpace.single j 1) i

def pullbackMetric {d : ℕ} (Φ : Rd d → Rd d) (g : AnisoMatR d) : AnisoMatR d :=
  fun x =>
    let J := clmToMat (fderiv ℝ Φ x)
    Jᵀ * g (Φ x) * J

def metricPullbackDefect {d : ℕ} (G J : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((G⁻¹ * (Jᵀ * J - G)) * (G⁻¹ * (Jᵀ * J - G))).trace

def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Rd d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))

def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Rd d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)

def AdmissibleCurve {d : ℕ} (Ω : Set (Rd d)) (p q : Rd d) (γ : ℝ → Rd d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ

def riemDist {d : ℕ} (Ω : Set (Rd d)) (g : AnisoMatR d) (p q : Rd d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

def mcshaneExt {d : ℕ} (Ω B : Set (Rd d)) (g : AnisoMatR d) (φ : Rd d → ℝ) (x : Rd d) : ℝ :=
  sInf ((fun p => φ p + riemDist Ω g x p) '' B)

def closedBox3 (a : ℝ) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, -a / 2 ≤ x j ∧ x j ≤ a / 2}

def conformalMetric3 (ρ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => (ρ x ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def riemVolumeBox (L : ℝ) (g : AnisoMatR 3) : ℝ :=
  ∫ x in boxSetND stdBasis3 L, Real.sqrt (g x).det

abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Complexified domain Fourier transform evaluated at complex wavevector `ξre + i ξim ∈ ℂᵈ`:
`∫_{x ∈ Ω} exp(i (⟨ξre, x⟩ + i ⟨ξim, x⟩)) dx`. -/
def domainFourierComplex {d : ℕ} (Ω : Set (Rd d)) (ξre ξim : Rd d) : ℂ :=
  ∫ x in Ω, Complex.exp (Complex.I * (((⟪ξre, x⟫ : ℝ) : ℂ) + Complex.I * ((⟪ξim, x⟫ : ℝ) : ℂ)))

/-- Open positive quadrant `{x ∈ ℝ² | 0 < x₀ ∧ 0 < x₁}`. -/
def quadrant2D : Set R2 := {x : R2 | ∀ j : Fin 2, 0 < x j}

/-- Open 2D corner square `{x ∈ ℝ² | ∀ j, 0 < x j ∧ x j < δ}`. -/
def cornerSquare2D (δ : ℝ) : Set R2 := {x : R2 | ∀ j : Fin 2, 0 < x j ∧ x j < δ}

/-- Linear shear map mapping the positive quadrant onto the convex sector of opening angle `α`. -/
def wedgeCLM2D (α : ℝ) : R2 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 ![y 0 + Real.cos α * y 1, Real.sin α * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }

/-- Open infinite 2D wedge of opening angle `α`. -/
def wedge2D (α : ℝ) : Set R2 := wedgeCLM2D α '' quadrant2D

/-- Open 2D corner rhombus of side `δ` and opening angle `α`. -/
def wedgeCorner2D (α δ : ℝ) : Set R2 := wedgeCLM2D α '' cornerSquare2D δ

/-- `Ω ⊂ ℝ²` has a protruding convex corner of opening angle `α ∈ (0, π)` and size `δ > 0` at
vertex `x₀` in orthogonal orientation `U`. -/
def HasConvexCorner2D (Ω : Set R2) (x₀ : R2) (U : R2 ≃ₗᵢ[ℝ] R2) (α δ : ℝ) : Prop :=
  0 < α ∧ α < Real.pi ∧ 0 < δ ∧
    ((fun y => x₀ + U y) '' wedgeCorner2D α δ) ⊆ Ω ∧
    Ω ⊆ ((fun y => x₀ + U y) '' wedge2D α)

/-- Open equilateral triangle of side length `1` in `ℝ²` (`α = π / 3` at the origin). -/
def equilateralTriangle2D : Set R2 :=
  {x : R2 | 0 < x 1 ∧ x 1 < Real.sqrt 3 * x 0 ∧ Real.sqrt 3 * x 0 + x 1 < Real.sqrt 3}

/-- Open positive octant `{x ∈ ℝ³ | ∀ j, 0 < x j}`. -/
def octant3D : Set R3 := {x : R3 | ∀ j : Fin 3, 0 < x j}

/-- Open 3D corner cube `{x ∈ ℝ³ | ∀ j, 0 < x j ∧ x j < δ}`. -/
def cornerCube (δ : ℝ) : Set R3 := {x : R3 | ∀ j : Fin 3, 0 < x j ∧ x j < δ}

/-- Translated and orthogonally rotated positive octant `x₀ + U(octant3D)`. -/
def shiftedOctant3D (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) : Set R3 :=
  {x : R3 | U.symm (x - x₀) ∈ octant3D}

/-- Translated and orthogonally rotated 3D corner cube `x₀ + U(cornerCube δ)`. -/
def shiftedCornerCube (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (δ : ℝ) : Set R3 :=
  {x : R3 | U.symm (x - x₀) ∈ cornerCube δ}

/-- `Ω ⊂ ℝ³` has a right-angled protruding octant corner of size `δ > 0` at `x₀` in orientation `U`. -/
def HasRightCorner3D (Ω : Set R3) (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (δ : ℝ) : Prop :=
  0 < δ ∧ shiftedCornerCube x₀ U δ ⊆ Ω ∧ Ω ⊆ shiftedOctant3D x₀ U

/-- Linear shear map mapping the positive octant onto the 3D prismatic wedge of dihedral angle `α`. -/
def wedgeCLM3D (α : ℝ) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 ![y 0 + Real.cos α * y 1, Real.sin α * y 1, y 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }

/-- Open infinite 3D prismatic wedge of dihedral angle `α`. -/
def wedge3D (α : ℝ) : Set R3 := wedgeCLM3D α '' octant3D

/-- Open 3D corner prism of side `δ` and dihedral angle `α`. -/
def wedgeCorner3D (α δ : ℝ) : Set R3 := wedgeCLM3D α '' cornerCube δ

/-- `Ω ⊂ ℝ³` has a protruding prismatic corner of dihedral angle `α ∈ (0, π)` and size `δ > 0`
at vertex `x₀` in orthogonal orientation `U`. -/
def HasDihedralCorner3D (Ω : Set R3) (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (α δ : ℝ) : Prop :=
  0 < α ∧ α < Real.pi ∧ 0 < δ ∧
    ((fun y => x₀ + U y) '' wedgeCorner3D α δ) ⊆ Ω ∧
    Ω ⊆ ((fun y => x₀ + U y) '' wedge3D α)

/-- Open 3D equilateral triangular prism of side `1` and height `1` (`α = π / 3`). -/
def triangularPrism3D : Set R3 :=
  {x : R3 | 0 < x 1 ∧ x 1 < Real.sqrt 3 * x 0 ∧
    Real.sqrt 3 * x 0 + x 1 < Real.sqrt 3 ∧ 0 < x 2 ∧ x 2 < 1}


theorem ball3D_not_hasPompeiuProperty_and_schiffer_eigenfunction {R : ℝ} (hR : 0 < R) :
    (∀ n : ℕ, 1 ≤ n →
      ∃ t ∈ Set.Ioo ((n : ℝ) * π) ((n : ℝ) * π + π / 2), Real.sin t = t * Real.cos t) ∧
    (¬ HasPompeiuProperty (closedBall (0 : R3) R)) ∧
    (∀ t : ℝ, 0 < t → Real.sin t = t * Real.cos t →
      let k : ℝ := t / R
      let u : R3 → ℂ := ballSchifferEigenfunc k
      (∀ x : R3, x ≠ 0 → Δ u x + ((k : ℂ) ^ 2) * u x = 0) ∧
      (∀ x : R3, ‖x‖ = R → u x = (Real.cos t : ℂ)) ∧
      (∀ x : R3, ‖x‖ = R → fderiv ℝ u x ((R⁻¹ : ℝ) • x) = 0) ∧
      (u 0 = 1 ∧ u (R • EuclideanSpace.basisFun (Fin 3) ℝ 0) = (Real.cos t : ℂ) ∧
        u 0 ≠ u (R • EuclideanSpace.basisFun (Fin 3) ℝ 0))) :=
  ⟨fun n hn => MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.exists_infinite_schiffer_ball_roots n hn,
   MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ball3D_not_hasPompeiuProperty hR,
   fun _ ht hroot => MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ball3D_explicit_schiffer_neumann_eigenfunction hR ht hroot⟩

theorem box_no_schiffer_overdetermined_eigenfunction_ND {m : ℕ} (hd : 2 ≤ m + 1)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    {c : ℂ} (hc : c ≠ 0) {u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ boxSetND b L, Δ u x + (k : ℂ) ^ 2 * u x = 0)
    (hdir : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      u (boxPoint b j (L / 2) y) = c ∧ u (boxPoint b j (-L / 2) y) = c)
    (hneu : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv b j u (boxPoint b j (L / 2) y) = 0 ∧
        dirDeriv b j u (boxPoint b j (-L / 2) y) = 0) :
    False :=
  MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.box_no_schiffer_overdetermined_eigenfunction_ND
    hd b hL hk hc hu hpde hdir hneu

theorem ellipsoid_no_schiffer_zero_sphere_ND {d : ℕ} (hd : 2 ≤ d)
    (A : Rd d ≃L[ℝ] Rd d) {u v : Rd d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hnonsph : ‖ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d) u‖ ≠
      ‖ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d) v‖)
    {k : ℝ} (hk : 0 < k) :
    ¬ HasSchifferZeroSphere (A '' closedBall (0 : Rd d) 1) k :=
  MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ellipsoid_no_schiffer_zero_sphere_ND
    hd A hu hv hnonsph hk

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
          (‖𝓕 B₁ ξ‖ ^ 2 + ‖𝓕 B₂ ξ‖ ^ 2)) :=
  MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.two_ball_pompeiu_stability_3D hR hf

theorem burago_ivanov_filling_volume_stability_and_rigidity_3D {L : ℝ} (hL : 0 < L)
    {g : AnisoMatR 3} (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ)
    (hbdry : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
      Φ (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y)
    (hgrad : ∀ x ∈ boxSetND stdBasis3 L, ∀ i : Fin 3,
      dotProduct (gradVec (fun y => Φ y i) x)
        ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) :
    L ^ 3 ≤ riemVolumeBox L g ∧
    (∫ x in boxSetND stdBasis3 L,
        metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
      6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3)) ∧
    (riemVolumeBox L g = L ^ 3 → ∀ x ∈ boxSetND stdBasis3 L,
      g x = pullbackMetric Φ (fun _ => 1) x ∧ 0 < (clmToMat (fderiv ℝ Φ x)).det) :=
  ⟨MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.burago_ivanov_filling_volume_minimality_3D
      hL hg_cont hg_pd hΦ hbdry hgrad,
   MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.burago_ivanov_quantitative_L2_stability_3D
      hL hg_cont hg_pd hΦ hbdry hgrad,
   fun hvol => MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.michel_boundary_rigidity_burago_ivanov_3D
      hL hg_cont hg_pd hΦ hbdry hgrad hvol⟩

set_option maxHeartbeats 800000 in
theorem michel_boundary_rigidity_from_mcshane_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : boxSetND stdBasis3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hΦ_c2 : ContDiff ℝ 2 (fun x : R3 =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        mcshaneExt Ω B g (fun p => p i) x))) :
    let Φ : R3 → R3 := fun x =>
      WithLp.toLp 2 (fun i : Fin 3 => mcshaneExt Ω B g (fun p => p i) x)
    L ^ 3 ≤ riemVolumeBox L g ∧
    (∫ x in boxSetND stdBasis3 L,
        metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
      6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3)) ∧
    (riemVolumeBox L g = L ^ 3 → ∀ x ∈ boxSetND stdBasis3 L,
      g x = pullbackMetric Φ (fun _ => 1) x ∧ 0 < (clmToMat (fderiv ℝ Φ x)).det) :=
  MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.michel_boundary_rigidity_from_mcshane_3D
    hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom hΦ_c2

theorem michel_metric_domination_stability_and_rigidity_3D {L : ℝ} (hL : 0 < L)
    {g : AnisoMatR 3} (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hdom : ∀ x ∈ boxSetND stdBasis3 L, ∀ v : Fin 3 → ℝ,
      dotProduct v v ≤ dotProduct v ((g x).mulVec v)) :
    L ^ 3 ≤ riemVolumeBox L g ∧
    (∫ x in boxSetND stdBasis3 L,
        metricPullbackDefect (g x) 1 * Real.sqrt (g x).det ≤
      6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3)) ∧
    (riemVolumeBox L g = L ^ 3 → ∀ x ∈ boxSetND stdBasis3 L, g x = 1) :=
  MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov.michel_metric_domination_stability_and_rigidity_3D
    hL hg_cont hg_pd hdom


theorem hasSchifferZeroSphere_implies_zero_variety_ND {d : ℕ} {Ω : Set (Rd d)} {R k : ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Ω ⊆ closedBall (0 : Rd d) R)
    (hzero : HasSchifferZeroSphere Ω k) {ξre ξim : Rd d}
    (hre : ‖ξre‖ ^ 2 - ‖ξim‖ ^ 2 = k ^ 2) (horth : ⟪ξre, ξim⟫ = 0) :
    domainFourierComplex Ω ξre ξim = 0 := by
  let ξc : MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.ComplexVec d := ⟨ξre, ξim⟩
  have hvar : MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.cdotND ξc ξc = (k : ℂ) ^ 2 := by
    rw [MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.cdotND_self]
    change ((‖ξre‖ ^ 2 - ‖ξim‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * ⟪ξre, ξim⟫ : ℝ) : ℂ) = (k : ℂ) ^ 2
    rw [hre, horth]
    push_cast
    ring
  exact MathlibExt.Analysis.Scattering.SchifferCornerObstruction.hasSchifferZeroSphere_implies_zero_variety_ND
    hΩ_meas hΩ_bdd hzero hvar

theorem convex_corner_domain_2D_no_schiffer_zero_sphere {Ω : Set R2} {R : ℝ} {x₀ : R2}
    {U : R2 ≃ₗᵢ[ℝ] R2} {α δ k : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Ω ⊆ closedBall (0 : R2) R) (hcorner : HasConvexCorner2D Ω x₀ U α δ) :
    ¬ HasSchifferZeroSphere Ω k := by
  have hw : wedgeCLM2D α = MathlibExt.Analysis.Scattering.SchifferCornerObstruction.wedgeCLM2D α := by
    ext y i; fin_cases i <;> rfl
  have hcorner' : MathlibExt.Analysis.Scattering.SchifferCornerObstruction.HasConvexCorner2D Ω x₀ U α δ := by
    rcases hcorner with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [← hw]
      exact h4 ⟨wedgeCLM2D α y, ⟨y, hy, rfl⟩, rfl⟩
    · intro x hx
      rcases h5 hx with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hw]
      exact ⟨MathlibExt.Analysis.Scattering.SchifferCornerObstruction.wedgeCLM2D α y, ⟨y, hy, rfl⟩, rfl⟩
  exact MathlibExt.Analysis.Scattering.SchifferCornerObstruction.convex_corner_domain_2D_no_schiffer_zero_sphere
    hΩ_meas hΩ_bdd hcorner'

theorem right_corner_domain_3D_no_schiffer_zero_sphere {Ω : Set R3} {R : ℝ} {x₀ : R3}
    {U : R3 ≃ₗᵢ[ℝ] R3} {δ k : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Ω ⊆ closedBall (0 : R3) R) (hcorner : HasRightCorner3D Ω x₀ U δ) :
    ¬ HasSchifferZeroSphere Ω k :=
  MathlibExt.Analysis.Scattering.SchifferCornerObstruction.right_corner_domain_3D_no_schiffer_zero_sphere
    hΩ_meas hΩ_bdd hcorner

theorem dihedral_corner_domain_3D_no_schiffer_zero_sphere {Ω : Set R3} {R : ℝ} {x₀ : R3}
    {U : R3 ≃ₗᵢ[ℝ] R3} {α δ k : ℝ} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Ω ⊆ closedBall (0 : R3) R) (hcorner : HasDihedralCorner3D Ω x₀ U α δ) :
    ¬ HasSchifferZeroSphere Ω k := by
  have hw : wedgeCLM3D α = MathlibExt.Analysis.Scattering.SchifferCornerObstruction.wedgeCLM3D α := by
    ext y i; fin_cases i <;> rfl
  have hcorner' : MathlibExt.Analysis.Scattering.SchifferCornerObstruction.HasDihedralCorner3D Ω x₀ U α δ := by
    rcases hcorner with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [← hw]
      exact h4 ⟨wedgeCLM3D α y, ⟨y, hy, rfl⟩, rfl⟩
    · intro x hx
      rcases h5 hx with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hw]
      exact ⟨MathlibExt.Analysis.Scattering.SchifferCornerObstruction.wedgeCLM3D α y, ⟨y, hy, rfl⟩, rfl⟩
  exact MathlibExt.Analysis.Scattering.SchifferCornerObstruction.dihedral_corner_domain_3D_no_schiffer_zero_sphere
    hΩ_meas hΩ_bdd hcorner'

theorem equilateralTriangle2D_and_triangularPrism3D_no_schiffer_zero_sphere {k : ℝ} :
    ¬ HasSchifferZeroSphere equilateralTriangle2D k ∧
    ¬ HasSchifferZeroSphere triangularPrism3D k :=
  ⟨MathlibExt.Analysis.Scattering.SchifferCornerObstruction.equilateralTriangle2D_no_schiffer_zero_sphere,
   MathlibExt.Analysis.Scattering.SchifferCornerObstruction.triangularPrism3D_no_schiffer_zero_sphere⟩


theorem gromov_flat_filling_volume_minimality_lipschitz_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : closedBox3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) :
    L ^ 3 ≤ riemVolumeBox L g :=
  MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D.gromov_flat_filling_volume_minimality_lipschitz_3D
    hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom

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
        6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3) + η :=
  MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D.gromov_flat_filling_quantitative_stability_lipschitz_3D
    hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom hη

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
          metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤ η :=
  MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D.gromov_flat_filling_approx_isometry_lipschitz_3D
    hL hg_cont hg_pd hQ_sub_int hB_sub hfaces_B hconn hdom hvol hη

theorem euclidean_cube_boundary_filling_witness {L : ℝ} (hL : 0 < L) :
    let g : AnisoMatR 3 := fun _ => 1
    let Ω : Set R3 := Set.univ
    let B : Set R3 := {x ∈ closedBox3 L | ∃ j : Fin 3, x j = L / 2 ∨ x j = -L / 2}
    Continuous g ∧ (∀ x, (g x).PosDef) ∧
    closedBox3 L ⊆ interior Ω ∧ B ⊆ Ω ∧
    (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B) ∧
    (∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ) ∧
    (∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q) ∧
    riemVolumeBox L g = L ^ 3 := by
  have hw := MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D.euclidean_cube_filling_witness hL
  rcases hw with ⟨hg_c, hg_pd, hQ, _, hfaces, hconn, hdom, hvol⟩
  have hinner : ∀ (j : Fin 3) (x : R3), ⟪stdBasis3 j, x⟫ = x j := fun j x => by
    have heq : stdBasis3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [stdBasis3, EuclideanSpace.basisFun_apply]
    rw [heq]; simp [EuclideanSpace.inner_single_left]
  refine ⟨hg_c, hg_pd, hQ, Set.subset_univ _, fun j y hy => ?_, hconn,
    fun p hp q hq => hdom p hp.1 q hq.1, hvol⟩
  refine ⟨⟨(hfaces j y hy).1, ⟨j, Or.inl ?_⟩⟩, ⟨(hfaces j y hy).2, ⟨j, Or.inr ?_⟩⟩⟩
  · have h := MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.boxPoint_inner_same stdBasis3 j (L / 2) y
    rwa [hinner] at h
  · have h := MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.boxPoint_inner_same stdBasis3 j (-L / 2) y
    rwa [hinner] at h


theorem conformal_flat_filling_stability_and_rigidity_3D {L : ℝ} (hL : 0 < L) :
    (∀ {ρ : R3 → ℝ}, Continuous ρ → (∀ x, 0 < ρ x) → ∀ {Ω : Set R3}, closedBox3 L ⊆ Ω →
      ∀ j : Fin 3,
      (∀ y ∈ boxCube 2 L,
        ‖boxPoint stdBasis3 j (-L / 2) y - boxPoint stdBasis3 j (L / 2) y‖ ≤
          riemDist Ω (conformalMetric3 ρ) (boxPoint stdBasis3 j (-L / 2) y)
            (boxPoint stdBasis3 j (L / 2) y)) →
      L ^ 3 + 2 * ∫ x in boxSetND stdBasis3 L, (ρ x - 1) ^ 2 ≤
          riemVolumeBox L (conformalMetric3 ρ) ∧
        (riemVolumeBox L (conformalMetric3 ρ) = L ^ 3 → ∀ x ∈ closedBox3 L, ρ x = 1)) ∧
    ((∀ p ∈ closedBox3 L, ∀ q ∈ closedBox3 L,
        ‖p - q‖ ≤ riemDist Set.univ (conformalMetric3 fun _ => (2 : ℝ)) p q) ∧
      riemVolumeBox L (conformalMetric3 fun _ => (2 : ℝ)) = 8 * L ^ 3 ∧
      L ^ 3 < riemVolumeBox L (conformalMetric3 fun _ => (2 : ℝ))) :=
  ⟨fun {_} hc hρ {_} hΩ j hdom =>
      ⟨MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_filling_volume_stability_3D
          hL hc hρ hΩ j hdom,
       MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_filling_rigidity_3D
          hL hc hρ hΩ j hdom⟩,
   let hw := MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D.conformal_filling_witnesses hL
   ⟨hw.1, hw.2.1, hw.2.2.1⟩⟩

end
end GeometricRigiditySchifferPompeiuChallenge
