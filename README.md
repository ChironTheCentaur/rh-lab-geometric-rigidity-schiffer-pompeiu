# Geometric Boundary Rigidity (Burago–Ivanov / Michel), Schiffer's Conjecture, and Quantitative Pompeiu Stability (Lean 4)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone Lean 4 (`v4.36.0`) + Mathlib package, 2026-12-22.

> **AI disclosure.** The Lean proofs and verification scaffolding in this package were developed with AI assistance under the author's direction. Every proof in `Palomar/Solution.lean` and `MathlibExt/*` is checked from scratch by the Lean 4 kernel (`#print axioms` reports strictly Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound` — zero `sorry` in proof-bearing files, zero `native_decide`, zero custom axioms). `Palomar/Challenge.lean` is the Palomar statement file containing seven deliberate `sorry` placeholders checked against `Palomar/Solution.lean`.

## Main Formalized Theorems (`Palomar/Challenge.lean` statements; proved in `Palomar/Solution.lean`)

1. **`ball3D_not_hasPompeiuProperty_and_schiffer_eigenfunction`**: every 3D ball `closedBall 0 R` (`R > 0`) fails `HasPompeiuProperty` and admits infinitely many explicit non-constant radial spherical-Bessel Schiffer overdetermined Neumann eigenfunctions (`tan t = t`).
2. **`box_no_schiffer_overdetermined_eigenfunction_ND`**: no nontrivial `C²` Schiffer overdetermined Neumann eigenfunction exists on any rotated box in `ℝᵈ` (`d ≥ 2`).
3. **`ellipsoid_no_schiffer_zero_sphere_ND`**: no non-spherical ellipsoid in `ℝᵈ` (`d ≥ 2`) admits a Schiffer zero-sphere.
4. **`two_ball_pompeiu_stability_3D`**: Zalcman's 3D two-ball (`R` and `2R`) Pompeiu uniqueness paired with compactness-free explicit pointwise frequency and global `H² → L²` stability (`9 / (π² R⁶)`).
5. **`burago_ivanov_filling_volume_stability_and_rigidity_3D`**: Burago–Ivanov (*Annals of Math.* 2010) 3D filling-volume minimality `L³ ≤ Vol(Q_L, g)`, compactness-free intrinsic `L²(Q_L, g)` spectral-AM-GM stability with dimension-only constant `6 (√3 + 1)²`, and global nonlinear rigidity `Vol(Q_L, g) = L³ ⟹ g = Φ^* I₃ ∧ det DΦ > 0`.
6. **`michel_boundary_rigidity_from_mcshane_3D`**: end-to-end Michel (1981) boundary rigidity on `Q_L` from boundary distance dominance `‖p - q‖ ≤ d_g(p, q)` via McShane coordinate extension (under `C²` regularity of the McShane map).
7. **`michel_metric_domination_stability_and_rigidity_3D`**: unconditional `L²` stability and rigidity for every continuous metric `g ⪰ I₃` on `Q_L` (zero auxiliary smoothing hypothesis).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
