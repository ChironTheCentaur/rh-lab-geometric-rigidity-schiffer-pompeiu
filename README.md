# Geometric Boundary Rigidity (Burago-Ivanov / Michel), Schiffer's Conjecture, Williams' Corner Obstruction, and Quantitative Pompeiu Stability

Standalone Lean 4 (v4.36.0) + Mathlib formalization uniting Schiffer's Conjecture, Williams' corner obstruction, the Pompeiu Problem, and Michel's Boundary Rigidity Conjecture via the Burago-Ivanov (Annals of Mathematics, 2010) filling-volume calibration method: (1) exact 3D ball counterexample with infinitely many explicit radial spherical-Bessel overdetermined Neumann eigenfunctions (tan t = t), complete Schiffer overdetermined Neumann rigidity for arbitrary rotated boxes and non-spherical ellipsoids in all dimensions d >= 2, and Zalcman's 3D two-ball (R and 2R) Pompeiu uniqueness paired with a compactness-free explicit global H^2 -> L^2 stability bound with constant 9 / (pi^2 R^6); (2) unconditional complex-variety continuation of Schiffer zero-spheres onto {zeta . zeta = k^2} in C^d for every bounded measurable domain and Williams' (1976) corner obstruction ruling out Schiffer zero-spheres for every bounded measurable 2D domain with any convex corner angle alpha in (0, pi) and every bounded measurable 3D domain with any right corner or arbitrary dihedral-angle corner alpha in (0, pi) (explicitly witnessed on the 2D equilateral triangle and 3D triangular prism); and (3) Burago-Ivanov 3D filling-volume minimality L^3 <= Vol(Q_L, g), compactness-free quantitative intrinsic L^2(Q_L, g) stability with constant 6 (sqrt(3) + 1)^2, global nonlinear rigidity g = Phi^* I_3, McShane boundary-distance extension bridge, and unconditional stability and rigidity for every continuous metric g >= I_3 on Q_L.

## Verified Compared Theorems (`Palomar.Challenge` / `Palomar.Solution`)

- `GeometricRigiditySchifferPompeiuChallenge.ball3D_not_hasPompeiuProperty_and_schiffer_eigenfunction`
- `GeometricRigiditySchifferPompeiuChallenge.box_no_schiffer_overdetermined_eigenfunction_ND`
- `GeometricRigiditySchifferPompeiuChallenge.ellipsoid_no_schiffer_zero_sphere_ND`
- `GeometricRigiditySchifferPompeiuChallenge.two_ball_pompeiu_stability_3D`
- `GeometricRigiditySchifferPompeiuChallenge.burago_ivanov_filling_volume_stability_and_rigidity_3D`
- `GeometricRigiditySchifferPompeiuChallenge.michel_boundary_rigidity_from_mcshane_3D`
- `GeometricRigiditySchifferPompeiuChallenge.michel_metric_domination_stability_and_rigidity_3D`
- `GeometricRigiditySchifferPompeiuChallenge.hasSchifferZeroSphere_implies_zero_variety_ND`
- `GeometricRigiditySchifferPompeiuChallenge.convex_corner_domain_2D_no_schiffer_zero_sphere`
- `GeometricRigiditySchifferPompeiuChallenge.right_corner_domain_3D_no_schiffer_zero_sphere`
- `GeometricRigiditySchifferPompeiuChallenge.dihedral_corner_domain_3D_no_schiffer_zero_sphere`
- `GeometricRigiditySchifferPompeiuChallenge.equilateralTriangle2D_and_triangularPrism3D_no_schiffer_zero_sphere`

## Verification

Built and audited under Lean `4.36.0` and Mathlib `v4.36.0` (`334` `MathlibExt` modules, zero `sorry`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`):

```bash
python3 check.py
lake build Palomar.Challenge
```

## License & Attribution

Original work Copyright 2026 Skyler Niedzielski, licensed under the Apache License, Version 2.0 (`LICENSE`).
