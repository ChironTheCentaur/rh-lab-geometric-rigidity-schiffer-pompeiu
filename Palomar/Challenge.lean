/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Geometric Boundary Rigidity (Burago–Ivanov / Michel), Schiffer's Conjecture, and Quantitative Pompeiu Stability

Seven self-contained Mathlib-only full-operator theorems uniting two geometric inverse-problem
pillars:

1. `ball3D_not_hasPompeiuProperty_and_schiffer_eigenfunction`: 3D balls admit infinitely many
   Schiffer overdetermined Neumann eigenfunctions (`tan t = t`) and fail the Pompeiu property.
2. `box_no_schiffer_overdetermined_eigenfunction_ND`: Schiffer rigidity for arbitrary rotated
   boxes in `ℝᵈ` (`d ≥ 2`).
3. `ellipsoid_no_schiffer_zero_sphere_ND`: Schiffer / Pompeiu rigidity for all non-spherical
   ellipsoids in `ℝᵈ` (`d ≥ 2`).
4. `two_ball_pompeiu_stability_3D`: Zalcman's 3D two-ball (`R` and `2R`) Pompeiu uniqueness and
   compactness-free explicit global `H² → L²` stability with constant `9 / (π² R⁶)`.
5. `burago_ivanov_filling_volume_stability_and_rigidity_3D`: Burago–Ivanov (2010) 3D filling-volume
   minimality `L³ ≤ Vol(Q_L, g)`, compactness-free quantitative intrinsic `L²(Q_L, g)` stability
   with dimension-only constant `6 (√3 + 1)²`, and global nonlinear rigidity `g = Φ^* I₃`.
6. `michel_boundary_rigidity_from_mcshane_3D`: end-to-end Michel (1981) boundary rigidity on `Q_L`
   from boundary distance dominance via the McShane coordinate extension (given `C²` regularity).
7. `michel_metric_domination_stability_and_rigidity_3D`: unconditional quantitative `L²` stability
   and rigidity for every continuous metric `g ⪰ I₃` on `Q_L` (zero auxiliary smoothing hypothesis).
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

def riemVolumeBox (L : ℝ) (g : AnisoMatR 3) : ℝ :=
  ∫ x in boxSetND stdBasis3 L, Real.sqrt (g x).det

/-- **3D Ball Counterexample & Infinite Overdetermined Schiffer Spectrum (`∀ R > 0`):**
every 3D ball fails `HasPompeiuProperty` and admits infinitely many explicit non-constant radial
spherical-Bessel solutions `u(x) = sin(k‖x‖)/(k‖x‖)` to `(Δ + k²) u = 0` with constant Dirichlet
and zero Neumann traces on `∂B_R`. -/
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
        u 0 ≠ u (R • EuclideanSpace.basisFun (Fin 3) ℝ 0))) := by
  sorry

/-- **Schiffer Overdetermined Neumann Rigidity for Arbitrary Rotated Boxes (`∀ d ≥ 2`):**
no `C²` function solves `(Δ + k²) u = 0` on `boxSetND b L` with nonzero constant Dirichlet trace
and homogeneous Neumann trace on all `2d` faces. -/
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
  sorry

/-- **Schiffer / Pompeiu Rigidity for All Non-Spherical Ellipsoids (`∀ d ≥ 2`):**
no non-spherical ellipsoid `A '' closedBall 0 1` admits a Schiffer zero-sphere of radius `k > 0`. -/
theorem ellipsoid_no_schiffer_zero_sphere_ND {d : ℕ} (hd : 2 ≤ d)
    (A : Rd d ≃L[ℝ] Rd d) {u v : Rd d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hnonsph : ‖ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d) u‖ ≠
      ‖ContinuousLinearMap.adjoint (A : Rd d →L[ℝ] Rd d) v‖)
    {k : ℝ} (hk : 0 < k) :
    ¬ HasSchifferZeroSphere (A '' closedBall (0 : Rd d) 1) k := by
  sorry

/-- **Zalcman 3D Two-Ball (`R` and `2R`) Compactness-Free Quantitative Pompeiu Stability:**
explicit pointwise frequency bound and global `H² → L²` stability with constant `9 / (π² R⁶)`. -/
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
  sorry

/-- **Burago–Ivanov (2010) 3D Filling-Volume Minimality, Quantitative `L²` Stability & Rigidity:**
for any continuous positive-definite metric `g` and `C²` map `Φ` fixing `∂Q_L` with
`‖∇Φᵢ‖²_{g⁻¹} ≤ 1`, proves `L³ ≤ Vol(Q_L, g)`, intrinsic `L²(Q_L, g)` defect bound with explicit
constant `6 (√3 + 1)²`, and global nonlinear rigidity `Vol(Q_L, g) = L³ ⟹ g = Φ^* I₃ ∧ det DΦ > 0`. -/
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
      g x = pullbackMetric Φ (fun _ => 1) x ∧ 0 < (clmToMat (fderiv ℝ Φ x)).det) := by
  sorry

/-- **Michel (1981) Boundary Rigidity from Boundary Distance Domination via McShane Extension:**
connects `‖p - q‖ ≤ riemDist Ω g p q` on `B × B` to filling-volume minimality, `6 (√3 + 1)²`
intrinsic `L²` stability, and global nonlinear rigidity `g = Φ^* I₃` on `Q_L` under `C²` regularity
of the McShane coordinate map `Φ`. -/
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
      g x = pullbackMetric Φ (fun _ => 1) x ∧ 0 < (clmToMat (fderiv ℝ Φ x)).det) := by
  sorry

/-- **Unconditional Quantitative `L²` Stability & Rigidity for Metrics Dominating Euclidean `I₃`:**
for every continuous positive-definite metric `g ⪰ I₃` on `Q_L` (zero auxiliary smoothing or
curvature assumptions), proves `L³ ≤ Vol(Q_L, g)`, `6 (√3 + 1)²` `L²` stability, and `g = I₃`
when `Vol(Q_L, g) = L³`. -/
theorem michel_metric_domination_stability_and_rigidity_3D {L : ℝ} (hL : 0 < L)
    {g : AnisoMatR 3} (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hdom : ∀ x ∈ boxSetND stdBasis3 L, ∀ v : Fin 3 → ℝ,
      dotProduct v v ≤ dotProduct v ((g x).mulVec v)) :
    L ^ 3 ≤ riemVolumeBox L g ∧
    (∫ x in boxSetND stdBasis3 L,
        metricPullbackDefect (g x) 1 * Real.sqrt (g x).det ≤
      6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3)) ∧
    (riemVolumeBox L g = L ^ 3 → ∀ x ∈ boxSetND stdBasis3 L, g x = 1) := by
  sorry

end
end GeometricRigiditySchifferPompeiuChallenge
