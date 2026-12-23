/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D

/-!
# Exact Conformal Flat Filling Rigidity on the 3D Cube (AH66C)

For a conformally Euclidean metric `g = ρ² I₃` on `ℝ³` (`ρ` continuous and positive) we prove,
from the boundary distance domination `‖p - q‖ ≤ d_g(p, q)` between the two faces of ONE pair of
opposite faces of `Q_L = (-L/2, L/2]³` only:

1. **Line averages (`conformal_line_integral_ge`):** every straight chord orthogonal to the face
   pair has `ρ`-length at least `L`, i.e. `L ≤ ∫_{-L/2}^{L/2} ρ(boxPoint j t y) dt`.
2. **Mass bound (`conformal_integral_ge_cube`):** `L³ ≤ ∫_{Q_L} ρ`.
3. **Explicit quantitative filling stability (`conformal_filling_volume_stability_3D`):**
   $$\mathrm{Vol}(Q_L, \rho^2 I_3) = \int_{Q_L} \rho^3 \;\ge\; L^3 + 2\int_{Q_L} (\rho - 1)^2,$$
   from the pointwise identity `ρ³ - 3ρ + 2 = (ρ - 1)² (ρ + 2)`. No `η` loss and the explicit
   constant `2` (compare the `6 (√3 + 1)²` and `+ η` of AH66 for general metrics).
4. **Exact rigidity at equality (`conformal_filling_rigidity_3D`):** if moreover
   `Vol(Q_L, ρ² I₃) = L³`, then `ρ = 1` on the whole closed cube, i.e. `g = I₃` there. This is
   the exact equality case that AH66 (`GromovFlatFillingLipschitz3D`) leaves open, settled in the
   conformal class.
5. **AH66-form corollary, witnesses and capstone:** the same statements under AH66's six-face
   hypotheses; constant witnesses `ρ ≡ c` with `c ≥ 1` satisfying the hypotheses with
   `Vol = c³ L³` (strict excess for `c > 1`, equality for `c = 1`).

### Honest scope
- This is FILLING rigidity: one-sided domination `d_g ≥ d_euc` plus the volume. Michel's boundary
  rigidity assumes `d_g = d_euc` on the boundary and no volume hypothesis; turning equal boundary
  distances into `Vol_g ≤ L³` needs the Santaló formula for the geodesic flow of `g` (simple `g`),
  which is not formalized here. So this does not prove Mukhometov's conformal boundary rigidity
  in 3D, only its filling half.
- The argument is classical (chords as test curves, as in Croke 1991 and Mukhometov); known
  mathematics, formalized here with data on only two opposite faces.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D

open MeasureTheory Filter Topology Real Matrix Set
open scoped BigOperators RealInnerProductSpace ENNReal

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov
open MathlibExt.Analysis.Scattering.GromovFlatFillingLipschitz3D

/-! ## Section 1: Conformal metric, speed and volume -/

section ConformalMetric

/-- Conformally Euclidean metric `g(x) = ρ(x)² I₃` on `ℝ³`. -/
noncomputable def conformalMetric3 (ρ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => (ρ x ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem stdBasis3_eq_single (j : Fin 3) : stdBasis3 j = EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [stdBasis3, EuclideanSpace.basisFun_apply]

theorem inner_stdBasis3_eq_apply (j : Fin 3) (x : R3) : ⟪stdBasis3 j, x⟫ = x j := by
  rw [stdBasis3_eq_single]
  simp [EuclideanSpace.inner_single_left]

theorem norm_stdBasis3 (j : Fin 3) : ‖stdBasis3 j‖ = 1 :=
  stdBasis3.orthonormal.1 j

/-- The conformal speed is `ρ(x) ‖v‖`. -/
theorem riemSpeed_conformalMetric3 {ρ : R3 → ℝ} {x : R3} (hx : 0 ≤ ρ x) (v : R3) :
    riemSpeed (conformalMetric3 ρ) x v = ρ x * ‖v‖ := by
  unfold riemSpeed conformalMetric3
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  rw [hdot, show ρ x ^ 2 * ‖v‖ ^ 2 = (ρ x * ‖v‖) ^ 2 by ring]
  exact Real.sqrt_sq (mul_nonneg hx (norm_nonneg _))

/-- `√(det(ρ² I₃)) = ρ³` for `ρ ≥ 0`. -/
theorem sqrt_det_conformalMetric3 {ρ : R3 → ℝ} {x : R3} (hx : 0 ≤ ρ x) :
    Real.sqrt (conformalMetric3 ρ x).det = ρ x ^ 3 := by
  unfold conformalMetric3
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    show (ρ x ^ 2) ^ 3 = (ρ x ^ 3) ^ 2 by ring]
  exact Real.sqrt_sq (pow_nonneg hx 3)

/-- `Vol(Q_L, ρ² I₃) = ∫_{Q_L} ρ³`. -/
theorem riemVolumeBox_conformalMetric3 (L : ℝ) {ρ : R3 → ℝ} (hρ : ∀ x, 0 ≤ ρ x) :
    riemVolumeBox L (conformalMetric3 ρ) = ∫ x in boxSetND stdBasis3 L, ρ x ^ 3 := by
  unfold riemVolumeBox
  congr 1
  funext x
  exact sqrt_det_conformalMetric3 (hρ x)

end ConformalMetric

/-! ## Section 2: Chords as test curves -/

section Chords

theorem boxSetND_stdBasis3_subset_closedBox3 (a : ℝ) :
    boxSetND stdBasis3 a ⊆ closedBox3 a := by
  intro x hx j
  have hj := hx j
  rw [inner_stdBasis3_eq_apply] at hj
  exact ⟨hj.1.le, hj.2⟩

theorem volume_boxSetND_stdBasis3_eq {a : ℝ} (ha : 0 ≤ a) :
    volume (boxSetND stdBasis3 a) = ENNReal.ofReal (a ^ 3) := by
  have hpre : boxCoordEquiv stdBasis3 ⁻¹' boxSetND stdBasis3 a = boxCube 3 a := by
    ext v
    simp only [Set.mem_preimage, boxSetND, boxCube, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    rw [boxCoordEquiv_inner]
  rw [← (measurePreserving_boxCoordEquiv stdBasis3).measure_preimage
    (measurableSet_boxSetND stdBasis3 a).nullMeasurableSet, hpre, volume_boxCube 3 ha]

/-- Points `boxPoint stdBasis3 j t y` with `t ∈ [-L/2, L/2]` and `y` in the face cube lie in the
closed cube. -/
theorem boxPoint_mem_closedBox3 {L : ℝ} (j : Fin 3) {t : ℝ} {y : Fin 2 → ℝ}
    (hlo : -L / 2 ≤ t) (hhi : t ≤ L / 2) (hy : y ∈ boxCube 2 L) :
    boxPoint stdBasis3 j t y ∈ closedBox3 L := fun m => by
  refine Fin.succAboveCases j ?_ ?_ m
  · have h := boxPoint_inner_same stdBasis3 j t y
    rw [inner_stdBasis3_eq_apply] at h; rw [h]; exact ⟨hlo, hhi⟩
  · intro k
    have h := boxPoint_inner_succAbove stdBasis3 j t y k
    rw [inner_stdBasis3_eq_apply] at h; rw [h]
    have hyk := hy k (Set.mem_univ k)
    exact ⟨hyk.1.le, hyk.2⟩

/-- Lengths of admissible curves are nonnegative, so `riemDist` is bounded by any admissible
curve's length. -/
theorem riemDist_le_curveLen {d : ℕ} {Ω : Set (Rd d)} {g : AnisoMatR d} {p q : Rd d}
    {γ : ℝ → Rd d} (hγ : AdmissibleCurve Ω p q γ) :
    riemDist Ω g p q ≤ riemCurveLen g γ 0 1 := by
  unfold riemDist
  refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, rfl⟩
  rintro _ ⟨σ, -, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

/-- The chord `s ↦ p + s • (q - p)` through the cube along axis `j`, rewritten as a `boxPoint`. -/
theorem chord_eq_boxPoint {L : ℝ} (j : Fin 3) (y : Fin 2 → ℝ) (s : ℝ) :
    boxPoint stdBasis3 j (-L / 2) y +
        s • (boxPoint stdBasis3 j (L / 2) y - boxPoint stdBasis3 j (-L / 2) y) =
      boxPoint stdBasis3 j (L * s + -L / 2) y := by
  rw [boxPoint_eq_add_smul stdBasis3 j (-L / 2) y, boxPoint_eq_add_smul stdBasis3 j (L / 2) y,
    boxPoint_eq_add_smul stdBasis3 j (L * s + -L / 2) y]
  module

theorem face_sub_face {L : ℝ} (j : Fin 3) (y : Fin 2 → ℝ) :
    boxPoint stdBasis3 j (L / 2) y - boxPoint stdBasis3 j (-L / 2) y = L • stdBasis3 j := by
  rw [boxPoint_eq_add_smul stdBasis3 j (-L / 2) y, boxPoint_eq_add_smul stdBasis3 j (L / 2) y]
  module

theorem norm_face_sub_face {L : ℝ} (hL : 0 < L) (j : Fin 3) (y : Fin 2 → ℝ) :
    ‖boxPoint stdBasis3 j (-L / 2) y - boxPoint stdBasis3 j (L / 2) y‖ = L := by
  rw [norm_sub_rev, face_sub_face, norm_smul, norm_stdBasis3, mul_one, Real.norm_eq_abs,
    abs_of_pos hL]

/-- **Chord length:** the conformal length of the straight chord between the two faces of axis
`j` at transverse position `y` equals `∫_{-L/2}^{L/2} ρ(boxPoint j t y) dt`. -/
theorem riemCurveLen_chord {L : ℝ} (hL : 0 < L) {ρ : R3 → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (j : Fin 3) (y : Fin 2 → ℝ) :
    riemCurveLen (conformalMetric3 ρ)
        (fun s => boxPoint stdBasis3 j (-L / 2) y +
          s • (boxPoint stdBasis3 j (L / 2) y - boxPoint stdBasis3 j (-L / 2) y)) 0 1 =
      ∫ t in (-L / 2)..(L / 2), ρ (boxPoint stdBasis3 j t y) := by
  unfold riemCurveLen
  have hderiv : ∀ s : ℝ,
      deriv (fun s => boxPoint stdBasis3 j (-L / 2) y +
        s • (boxPoint stdBasis3 j (L / 2) y - boxPoint stdBasis3 j (-L / 2) y)) s =
      L • stdBasis3 j := fun s => by
    have h : HasDerivAt (fun s : ℝ => boxPoint stdBasis3 j (-L / 2) y +
        s • (boxPoint stdBasis3 j (L / 2) y - boxPoint stdBasis3 j (-L / 2) y))
        ((1 : ℝ) • (boxPoint stdBasis3 j (L / 2) y - boxPoint stdBasis3 j (-L / 2) y)) s :=
      ((hasDerivAt_id' s).smul_const
        (boxPoint stdBasis3 j (L / 2) y - boxPoint stdBasis3 j (-L / 2) y)).const_add
        (boxPoint stdBasis3 j (-L / 2) y)
    rw [h.deriv, one_smul, face_sub_face]
  simp_rw [hderiv, riemSpeed_conformalMetric3 (hρ _), chord_eq_boxPoint, norm_smul,
    norm_stdBasis3, mul_one, Real.norm_eq_abs, abs_of_pos hL]
  rw [intervalIntegral.integral_mul_const]
  have hcv := intervalIntegral.integral_comp_mul_add
    (fun t => ρ (boxPoint stdBasis3 j t y)) (a := 0) (b := 1) hL.ne' (-L / 2)
  rw [hcv, smul_eq_mul, show L * 0 + -L / 2 = -L / 2 by ring,
    show L * 1 + -L / 2 = L / 2 by ring]
  field_simp

/-- **Line-integral lower bound:** if `‖p - q‖ ≤ d_g(p, q)` for the two face points of axis `j` at
transverse position `y`, the chord has `ρ`-integral at least `L`. -/
theorem conformal_line_integral_ge {L : ℝ} (hL : 0 < L) {ρ : R3 → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    {Ω : Set R3} (hΩ : closedBox3 L ⊆ Ω) (j : Fin 3) {y : Fin 2 → ℝ} (hy : y ∈ boxCube 2 L)
    (hdom : ‖boxPoint stdBasis3 j (-L / 2) y - boxPoint stdBasis3 j (L / 2) y‖ ≤
      riemDist Ω (conformalMetric3 ρ) (boxPoint stdBasis3 j (-L / 2) y)
        (boxPoint stdBasis3 j (L / 2) y)) :
    L ≤ ∫ t in (-L / 2)..(L / 2), ρ (boxPoint stdBasis3 j t y) := by
  have hadm : AdmissibleCurve Ω (boxPoint stdBasis3 j (-L / 2) y)
      (boxPoint stdBasis3 j (L / 2) y)
      (fun s => boxPoint stdBasis3 j (-L / 2) y +
        s • (boxPoint stdBasis3 j (L / 2) y - boxPoint stdBasis3 j (-L / 2) y)) := by
    refine ⟨by simp, by simp, fun s hs => ?_, contDiff_const.add (contDiff_id.smul contDiff_const)⟩
    simp only
    rw [chord_eq_boxPoint]
    refine hΩ (boxPoint_mem_closedBox3 j ?_ ?_ hy)
    · nlinarith [hs.1]
    · nlinarith [hs.2]
  have h := hdom.trans (riemDist_le_curveLen hadm)
  rwa [norm_face_sub_face hL, riemCurveLen_chord hL hρ] at h

end Chords

/-! ## Section 3: Mass bound, quantitative stability and exact rigidity -/

section Rigidity

theorem integrableOn_boxSetND_of_continuous {L : ℝ} {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND stdBasis3 L) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
    (boxSetND_stdBasis3_subset_closedBox3 L)

/-- Real form of `integral_boxSetND_eq_iterated`. -/
theorem integral_boxSetND_real_iterated {L : ℝ} (hL : 0 < L) (j : Fin 3) {f : R3 → ℝ}
    (hf : Continuous f) :
    ∫ x in boxSetND stdBasis3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint stdBasis3 j t y) := by
  have hfc : Continuous (fun x : R3 => ((f x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hf
  have hC := congrArg Complex.re (integral_boxSetND_eq_iterated stdBasis3 hL j hfc)
  have hin : ∀ y : Fin 2 → ℝ,
      (∫ t in (-L / 2)..(L / 2), ((f (boxPoint stdBasis3 j t y) : ℝ) : ℂ)) =
        ((∫ t in (-L / 2)..(L / 2), f (boxPoint stdBasis3 j t y) : ℝ) : ℂ) := fun y =>
    intervalIntegral.integral_ofReal
  simp_rw [hin] at hC
  have e1 : (∫ x in boxSetND stdBasis3 L, ((f x : ℝ) : ℂ)) =
      ((∫ x in boxSetND stdBasis3 L, f x : ℝ) : ℂ) := integral_ofReal
  have e2 : (∫ y in boxCube 2 L,
        ((∫ t in (-L / 2)..(L / 2), f (boxPoint stdBasis3 j t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint stdBasis3 j t y) : ℝ) : ℂ) :=
    integral_ofReal
  rw [e1, e2, Complex.ofReal_re, Complex.ofReal_re] at hC
  exact hC

theorem continuous_boxPoint_uncurry (j : Fin 3) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint stdBasis3 j p.2 p.1) := by
  have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint stdBasis3 j p.2 p.1) =
      fun p => boxPoint stdBasis3 j 0 p.1 + p.2 • stdBasis3 j :=
    funext fun p => boxPoint_eq_add_smul stdBasis3 j p.2 p.1
  rw [hfun]
  exact ((continuous_boxPoint stdBasis3 j 0).comp continuous_fst).add
    (continuous_snd.smul continuous_const)

/-- **Mass bound:** domination between the two faces of one axis `j` gives `L³ ≤ ∫_{Q_L} ρ`. -/
theorem conformal_integral_ge_cube {L : ℝ} (hL : 0 < L) {ρ : R3 → ℝ} (hρ_cont : Continuous ρ)
    (hρ : ∀ x, 0 ≤ ρ x) {Ω : Set R3} (hΩ : closedBox3 L ⊆ Ω) (j : Fin 3)
    (hdom : ∀ y ∈ boxCube 2 L,
      ‖boxPoint stdBasis3 j (-L / 2) y - boxPoint stdBasis3 j (L / 2) y‖ ≤
        riemDist Ω (conformalMetric3 ρ) (boxPoint stdBasis3 j (-L / 2) y)
          (boxPoint stdBasis3 j (L / 2) y)) :
    L ^ 3 ≤ ∫ x in boxSetND stdBasis3 L, ρ x := by
  rw [integral_boxSetND_real_iterated hL j hρ_cont]
  have hcont : Continuous (fun y : Fin 2 → ℝ =>
      ∫ t in (-L / 2)..(L / 2), ρ (boxPoint stdBasis3 j t y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (y : Fin 2 → ℝ) (t : ℝ) => ρ (boxPoint stdBasis3 j t y))
      (hρ_cont.comp (continuous_boxPoint_uncurry j)) _ _
  have hcube_cpt : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy k _ => ⟨(hy k (Set.mem_univ k)).1.le, (hy k (Set.mem_univ k)).2⟩
  have hint : IntegrableOn (fun y : Fin 2 → ℝ =>
      ∫ t in (-L / 2)..(L / 2), ρ (boxPoint stdBasis3 j t y)) (boxCube 2 L) volume :=
    (hcont.continuousOn.integrableOn_compact hcube_cpt).mono_set hsub
  have hfin : volume (boxCube 2 L) ≠ ∞ := by
    rw [volume_boxCube 2 hL.le]; exact ENNReal.ofReal_ne_top
  have hmono := setIntegral_mono_on (integrableOn_const hfin) hint (measurableSet_boxCube 2 L)
    (fun y hy => conformal_line_integral_ge hL hρ hΩ j hy (hdom y hy))
  rw [setIntegral_const, Measure.real, volume_boxCube 2 hL.le,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hmono
  calc L ^ 3 = L ^ 2 * L := by ring
    _ ≤ _ := hmono

/-- Pointwise `ρ³ ≥ 2 (ρ - 1)² + 3ρ - 2` for `ρ ≥ 0`, from `ρ³ - 3ρ + 2 = (ρ - 1)² (ρ + 2)`. -/
theorem cube_ge_stability_poly {r : ℝ} (hr : 0 ≤ r) : 2 * (r - 1) ^ 2 + 3 * r - 2 ≤ r ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (r - 1)) hr]

/-- **Explicit Quantitative Conformal Filling Stability (3D):** if `ρ` is continuous and positive
and `‖p - q‖ ≤ d_{ρ² I}(p, q)` between the two faces of one axis `j`, then
`Vol(Q_L, ρ² I₃) ≥ L³ + 2 ∫_{Q_L} (ρ - 1)²`. -/
theorem conformal_filling_volume_stability_3D {L : ℝ} (hL : 0 < L) {ρ : R3 → ℝ}
    (hρ_cont : Continuous ρ) (hρ : ∀ x, 0 < ρ x) {Ω : Set R3} (hΩ : closedBox3 L ⊆ Ω)
    (j : Fin 3)
    (hdom : ∀ y ∈ boxCube 2 L,
      ‖boxPoint stdBasis3 j (-L / 2) y - boxPoint stdBasis3 j (L / 2) y‖ ≤
        riemDist Ω (conformalMetric3 ρ) (boxPoint stdBasis3 j (-L / 2) y)
          (boxPoint stdBasis3 j (L / 2) y)) :
    L ^ 3 + 2 * ∫ x in boxSetND stdBasis3 L, (ρ x - 1) ^ 2 ≤
      riemVolumeBox L (conformalMetric3 ρ) := by
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => (hρ x).le
  rw [riemVolumeBox_conformalMetric3 L hρ0]
  have hmass := conformal_integral_ge_cube hL hρ_cont hρ0 hΩ j hdom
  set S := boxSetND stdBasis3 L
  have hI1 : IntegrableOn (fun x => (ρ x - 1) ^ 2) S volume :=
    integrableOn_boxSetND_of_continuous ((hρ_cont.sub continuous_const).pow 2)
  have hI2 : IntegrableOn ρ S volume := integrableOn_boxSetND_of_continuous hρ_cont
  have hI3 : IntegrableOn (fun x => ρ x ^ 3) S volume :=
    integrableOn_boxSetND_of_continuous (hρ_cont.pow 3)
  have hfin : volume S ≠ ∞ := by
    rw [volume_boxSetND_stdBasis3_eq hL.le]; exact ENNReal.ofReal_ne_top
  have hIc : IntegrableOn (fun _ : R3 => (2 : ℝ)) S volume := integrableOn_const hfin
  have hIa : IntegrableOn (fun x => 2 * (ρ x - 1) ^ 2) S volume := hI1.const_mul 2
  have hIb : IntegrableOn (fun x => 3 * ρ x) S volume := hI2.const_mul 3
  have hIab : IntegrableOn (fun x => 2 * (ρ x - 1) ^ 2 + 3 * ρ x) S volume := hIa.add hIb
  have hIall : IntegrableOn (fun x => 2 * (ρ x - 1) ^ 2 + 3 * ρ x - 2) S volume := hIab.sub hIc
  have hmono := setIntegral_mono_on hIall hI3
    (measurableSet_boxSetND stdBasis3 L) (fun x _ => cube_ge_stability_poly (hρ0 x))
  rw [integral_sub hIab hIc, integral_add hIa hIb, integral_const_mul, integral_const_mul,
    setIntegral_const, Measure.real, volume_boxSetND_stdBasis3_eq hL.le,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hmono
  linarith

/-- Open centered cube `(-L/2, L/2)³`. -/
def openBox3 (L : ℝ) : Set R3 := {x : R3 | ∀ j : Fin 3, -L / 2 < x j ∧ x j < L / 2}

theorem isOpen_openBox3 (L : ℝ) : IsOpen (openBox3 L) := by
  have heq : openBox3 L = ⋂ j : Fin 3, (fun x : R3 => x j) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
    ext x; simp [openBox3]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

theorem openBox3_subset_boxSetND (L : ℝ) : openBox3 L ⊆ boxSetND stdBasis3 L := by
  intro x hx j
  rw [inner_stdBasis3_eq_apply]
  exact ⟨(hx j).1, (hx j).2.le⟩

/-- The closed cube lies in the closure of the open cube (`L > 0`). -/
theorem closedBox3_subset_closure_openBox3 {L : ℝ} (hL : 0 < L) :
    closedBox3 L ⊆ closure (openBox3 L) := by
  intro x hx
  let c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hc_lt : ∀ n, c n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    dsimp only [c]; linarith
  have hc_pos : ∀ n, 0 < c n := fun n => by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    dsimp only [c]; linarith
  have hmem : ∀ n, c n • x ∈ openBox3 L := fun n j => by
    rw [PiLp.smul_apply, smul_eq_mul]
    have h1 := (hx j).1
    have h2 := (hx j).2
    have hc1 := hc_lt n
    have hc0 := hc_pos n
    constructor <;> nlinarith
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      refine h.congr fun n => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring_nf
    rw [sub_zero] at h'
    exact h'
  have hx_tend : Tendsto (fun n => c n • x) atTop (𝓝 x) := by
    simpa using hc_tend.smul_const x
  exact mem_closure_of_tendsto hx_tend (Eventually.of_forall hmem)

/-- **Exact Conformal Flat Filling Rigidity (3D):** if `ρ` is continuous and positive,
`‖p - q‖ ≤ d_{ρ² I}(p, q)` between the two faces of one axis `j`, and
`Vol(Q_L, ρ² I₃) = L³`, then `ρ = 1` on the whole closed cube `[-L/2, L/2]³`. -/
theorem conformal_filling_rigidity_3D {L : ℝ} (hL : 0 < L) {ρ : R3 → ℝ}
    (hρ_cont : Continuous ρ) (hρ : ∀ x, 0 < ρ x) {Ω : Set R3} (hΩ : closedBox3 L ⊆ Ω)
    (j : Fin 3)
    (hdom : ∀ y ∈ boxCube 2 L,
      ‖boxPoint stdBasis3 j (-L / 2) y - boxPoint stdBasis3 j (L / 2) y‖ ≤
        riemDist Ω (conformalMetric3 ρ) (boxPoint stdBasis3 j (-L / 2) y)
          (boxPoint stdBasis3 j (L / 2) y))
    (hvol : riemVolumeBox L (conformalMetric3 ρ) = L ^ 3) :
    ∀ x ∈ closedBox3 L, ρ x = 1 := by
  have hstab := conformal_filling_volume_stability_3D hL hρ_cont hρ hΩ j hdom
  rw [hvol] at hstab
  set f : R3 → ℝ := fun x => (ρ x - 1) ^ 2 with hf_def
  have hf_cont : Continuous f := (hρ_cont.sub continuous_const).pow 2
  have hint0 : ∫ x in boxSetND stdBasis3 L, f x = 0 := by
    have hnn : 0 ≤ ∫ x in boxSetND stdBasis3 L, f x :=
      setIntegral_nonneg (measurableSet_boxSetND stdBasis3 L) fun _ _ => sq_nonneg _
    linarith
  have hae : f =ᵐ[volume.restrict (boxSetND stdBasis3 L)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (integrableOn_boxSetND_of_continuous hf_cont)).mp hint0
  have hae' : f =ᵐ[volume.restrict (openBox3 L)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (openBox3_subset_boxSetND L) hae
  have heq : Set.EqOn f 0 (openBox3 L) :=
    Measure.eqOn_open_of_ae_eq hae' (isOpen_openBox3 L) hf_cont.continuousOn
      continuous_const.continuousOn
  have heq' : Set.EqOn f 0 (closure (openBox3 L)) := heq.closure hf_cont continuous_const
  intro x hx
  have h0 : (ρ x - 1) ^ 2 = 0 := heq' (closedBox3_subset_closure_openBox3 hL hx)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
  linarith

/-- On the closed cube the rigid metric is exactly the Euclidean metric. -/
theorem conformal_filling_rigidity_metric_eq_one_3D {L : ℝ} (hL : 0 < L) {ρ : R3 → ℝ}
    (hρ_cont : Continuous ρ) (hρ : ∀ x, 0 < ρ x) {Ω : Set R3} (hΩ : closedBox3 L ⊆ Ω)
    (j : Fin 3)
    (hdom : ∀ y ∈ boxCube 2 L,
      ‖boxPoint stdBasis3 j (-L / 2) y - boxPoint stdBasis3 j (L / 2) y‖ ≤
        riemDist Ω (conformalMetric3 ρ) (boxPoint stdBasis3 j (-L / 2) y)
          (boxPoint stdBasis3 j (L / 2) y))
    (hvol : riemVolumeBox L (conformalMetric3 ρ) = L ^ 3) :
    ∀ x ∈ closedBox3 L, conformalMetric3 ρ x = 1 := fun x hx => by
  unfold conformalMetric3
  rw [conformal_filling_rigidity_3D hL hρ_cont hρ hΩ j hdom hvol x hx, one_pow, one_smul]

end Rigidity

/-! ## Section 4: AH66-form corollary, witnesses and capstone -/

section Capstone

/-- **AH66-form corollary:** under exactly the boundary hypotheses of
`gromov_flat_filling_volume_minimality_lipschitz_3D` (six faces in `B`, `d_g ≥ d_euc` on
`B × B`), a conformal metric has `Vol ≥ L³ + 2 ∫ (ρ - 1)²`, and `Vol = L³` forces `ρ ≡ 1` on the
closed cube. -/
theorem conformal_filling_rigidity_of_faces_3D {L : ℝ} (hL : 0 < L) {ρ : R3 → ℝ}
    (hρ_cont : Continuous ρ) (hρ : ∀ x, 0 < ρ x) {Ω B : Set R3} (hΩ : closedBox3 L ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω (conformalMetric3 ρ) p q) :
    L ^ 3 + 2 * ∫ x in boxSetND stdBasis3 L, (ρ x - 1) ^ 2 ≤
        riemVolumeBox L (conformalMetric3 ρ) ∧
      (riemVolumeBox L (conformalMetric3 ρ) = L ^ 3 → ∀ x ∈ closedBox3 L, ρ x = 1) := by
  have hdom0 : ∀ y ∈ boxCube 2 L,
      ‖boxPoint stdBasis3 0 (-L / 2) y - boxPoint stdBasis3 0 (L / 2) y‖ ≤
        riemDist Ω (conformalMetric3 ρ) (boxPoint stdBasis3 0 (-L / 2) y)
          (boxPoint stdBasis3 0 (L / 2) y) := fun y hy =>
    hdom _ (hfaces_B 0 y hy).2 _ (hfaces_B 0 y hy).1
  exact ⟨conformal_filling_volume_stability_3D hL hρ_cont hρ hΩ 0 hdom0,
    conformal_filling_rigidity_3D hL hρ_cont hρ hΩ 0 hdom0⟩

/-- Constant conformal factor `ρ ≡ c` with `c ≥ 1` dominates Euclidean distance on all of
`Ω = ℝ³`. -/
theorem riemDist_const_conformal_ge {c : ℝ} (hc : 1 ≤ c) (p q : R3) :
    ‖p - q‖ ≤ riemDist Set.univ (conformalMetric3 fun _ => c) p q := by
  unfold riemDist
  have hne : ((fun γ => riemCurveLen (conformalMetric3 fun _ => c) γ 0 1) ''
      {γ | AdmissibleCurve Set.univ p q γ}).Nonempty :=
    ⟨_, ⟨fun t => p + t • (q - p), ⟨by simp, by simp, fun _ _ => Set.mem_univ _,
      contDiff_const.add (contDiff_id.smul contDiff_const)⟩, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨γ, ⟨h0, h1, -, hγ⟩, rfl⟩
  have hc0 : (0 : ℝ) ≤ c := by linarith
  unfold riemCurveLen
  simp_rw [riemSpeed_conformalMetric3 (ρ := fun _ => c) hc0]
  have hftc : γ 1 - γ 0 = ∫ t in (0 : ℝ)..1, deriv γ t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hγ.differentiable one_ne_zero t).hasDerivAt)
      ((contDiff_one_iff_deriv.mp hγ).2.intervalIntegrable 0 1)).symm
  have hcont : Continuous fun t => ‖deriv γ t‖ := (contDiff_one_iff_deriv.mp hγ).2.norm
  rw [intervalIntegral.integral_const_mul]
  calc ‖p - q‖ = ‖γ 1 - γ 0‖ := by rw [h0, h1, norm_sub_rev]
    _ = ‖∫ t in (0 : ℝ)..1, deriv γ t‖ := by rw [hftc]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ c * ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
        nlinarith

/-- Volume of the constant conformal metric: `Vol(Q_L, c² I₃) = c³ L³`. -/
theorem riemVolumeBox_const_conformal {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) :
    riemVolumeBox L (conformalMetric3 fun _ => c) = c ^ 3 * L ^ 3 := by
  rw [riemVolumeBox_conformalMetric3 L (ρ := fun _ => c) fun _ => hc, setIntegral_const,
    Measure.real, volume_boxSetND_stdBasis3_eq hL.le, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_comm]

/-- **Non-vacuity witness:** `ρ ≡ 2` satisfies every hypothesis of the six-face corollary
(with `Ω = ℝ³`, `B` = closed cube), is not `1`, and has strict volume excess
`Vol = 8 L³ > L³`; `ρ ≡ 1` attains equality. -/
theorem conformal_filling_witnesses {L : ℝ} (hL : 0 < L) :
    (∀ p ∈ closedBox3 L, ∀ q ∈ closedBox3 L,
        ‖p - q‖ ≤ riemDist Set.univ (conformalMetric3 fun _ => (2 : ℝ)) p q) ∧
      riemVolumeBox L (conformalMetric3 fun _ => (2 : ℝ)) = 8 * L ^ 3 ∧
      L ^ 3 < riemVolumeBox L (conformalMetric3 fun _ => (2 : ℝ)) ∧
      (∀ p ∈ closedBox3 L, ∀ q ∈ closedBox3 L,
        ‖p - q‖ ≤ riemDist Set.univ (conformalMetric3 fun _ => (1 : ℝ)) p q) ∧
      riemVolumeBox L (conformalMetric3 fun _ => (1 : ℝ)) = L ^ 3 := by
  have h2 := riemVolumeBox_const_conformal (c := 2) hL (by norm_num)
  have h1 := riemVolumeBox_const_conformal (c := 1) hL (by norm_num)
  refine ⟨fun p _ q _ => riemDist_const_conformal_ge (by norm_num) p q, ?_, ?_,
    fun p _ q _ => riemDist_const_conformal_ge le_rfl p q, ?_⟩
  · rw [h2]; norm_num
  · rw [h2]; have : 0 < L ^ 3 := by positivity
    linarith
  · rw [h1]; ring

/-- **Capstone (AH66C):** exact conformal flat filling rigidity on the 3D cube. -/
theorem conformal_flat_filling_rigidity_3D_capstone :
    (∀ {L : ℝ}, 0 < L → ∀ {ρ : R3 → ℝ}, Continuous ρ → (∀ x, 0 < ρ x) →
      ∀ {Ω : Set R3}, closedBox3 L ⊆ Ω → ∀ j : Fin 3,
      (∀ y ∈ boxCube 2 L,
        ‖boxPoint stdBasis3 j (-L / 2) y - boxPoint stdBasis3 j (L / 2) y‖ ≤
          riemDist Ω (conformalMetric3 ρ) (boxPoint stdBasis3 j (-L / 2) y)
            (boxPoint stdBasis3 j (L / 2) y)) →
      L ^ 3 + 2 * ∫ x in boxSetND stdBasis3 L, (ρ x - 1) ^ 2 ≤
          riemVolumeBox L (conformalMetric3 ρ) ∧
        (riemVolumeBox L (conformalMetric3 ρ) = L ^ 3 → ∀ x ∈ closedBox3 L, ρ x = 1)) ∧
    (∀ {L : ℝ}, 0 < L →
      riemVolumeBox L (conformalMetric3 fun _ => (2 : ℝ)) = 8 * L ^ 3 ∧
      L ^ 3 < riemVolumeBox L (conformalMetric3 fun _ => (2 : ℝ))) :=
  ⟨fun {_} hL {_} hc hρ {_} hΩ j hdom =>
      ⟨conformal_filling_volume_stability_3D hL hc hρ hΩ j hdom,
        conformal_filling_rigidity_3D hL hc hρ hΩ j hdom⟩,
    fun {_} hL => ⟨(conformal_filling_witnesses hL).2.1, (conformal_filling_witnesses hL).2.2.1⟩⟩

end Capstone

end MathlibExt.Analysis.Scattering.ConformalFlatFillingRigidity3D
