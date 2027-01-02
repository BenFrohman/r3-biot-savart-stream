# r3-biot-savart-stream

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23905424.svg)](https://doi.org/10.5281/zenodo.23905424)

[![certify.yml](https://github.com/BenFrohman/r3-biot-savart-stream/actions/workflows/certify.yml/badge.svg?branch=main)](https://github.com/BenFrohman/r3-biot-savart-stream/actions/workflows/certify.yml)

## Current official CI kernel certificate

[certificates/kernel-certificate-run47162051951-97656246/](certificates/kernel-certificate-run47162051951-97656246/) holds the unmodified CI artifact from [run 47162051951](https://github.com/BenFrohman/r3-biot-savart-stream/actions/runs/47162051951) on commit `97656246` (main), whose Lean sources match this branch. Quoted from its files:
- `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- `Build completed successfully (8269 jobs).`
- `RESULT: 0 hits`
- `AUDIT PASS: 62 theorems in 4 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- `RESULT: 5 of 5 modules replayed through the kernel, 0 failures`

The earlier certificate files in `certificates/` (run 43937843288) are kept unchanged as history.

## Kernel certificate

[certificates/CERTIFICATE.md](certificates/CERTIFICATE.md): commit `a823271`, `leanprover/lean4:v4.30.0-rc1`. `lake build` passes; the sorry/axiom scan finds 0 hits; **62 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`**; 5 of 5 modules replayed through the kernel, 0 failures ([CI run](https://github.com/BenFrohman/r3-biot-savart-stream/actions/runs/43937843288)).

Lean 4 + Mathlib (v4.30.0-rc1). Setting: ℝ³ = `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure.
It covers the stream-function fact ψ = (−Δ)⁻¹ω, u = curl ψ = BS ω, H = ½‖u‖² = ½⟨ω,ψ⟩
behind `RegularStreamRepresentative` in the tether development (commit 81357f6). The definitions
in `Ported.lean` are copied verbatim from there.

There is no `sorry` and there are no custom axioms. `AxiomAudit.lean` reports only `propext`,
`Classical.choice` and `Quot.sound`.

## 1. The original statement is false (proved, unconditional)

`IsGateauxRepresentative` tests against every differentiable divergence-free ε, and that
includes constant fields. The Biot–Savart integrand of a constant field is not integrable, so
its Bochner integral is 0. That forces H(ω) = 0.

- `not_regularStreamRepresentative_of_divergenceFreeTestField`: for every smooth, compactly supported,
  divergence-free ω with `KineticEnergyHamiltonian ω ≠ 0`, `¬ RegularStreamRepresentative ω`.
- `not_kineticEnergyCurlIdentityReg_of_divergenceFreeTestField`: in the same setting,
  `¬ KineticEnergyCurlIdentityReg ω`.
- The general forms are `not_regularStreamRepresentative` and
  `not_kineticEnergyCurlIdentityReg`. They take a differentiable ω whose BS integral converges
  at every point.
- `integrable_biotSavart_integrand` is proved: for continuous compactly supported f, the BS
  integrand is integrable at every x.

## 2. Corrected statement

The function class and the test class are the same: `DivergenceFreeTestField ω` means ω is `ContDiff ℝ ∞`,
compactly supported and divergence-free. The Gâteaux derivative (`IsGateauxRepresentativeOn`) is
tested only against `DivergenceFreeTestField`s.

Proved:
- `biotSavart_add_smul`: BS is linear.
- `kineticEnergy_add_smul`: the exact expansion
  H(ω+tε) = H(ω) + t∫⟨BSω,BSε⟩ + t²·½‖BSε‖².
- `hasDerivAt_kineticEnergy`: dH(ω)[ε] = ∫⟨BSω, BSε⟩.

These conditional results take the named Props in §3 as explicit hypotheses:
- `streamRepresentative` (needs `DivergenceFreeTestVelocityL2` and `VorticityStreamIntegrationByParts ω`): there is a ψ
  with `RegularField ψ`, ψ is a Gâteaux representative of H on DivergenceFree test fields, curl ψ = BS ω,
  and H(ω) = ½∫⟨ψ,ω⟩.
- `gateauxOn_unique` (needs `DivergenceFreeTestDense`): regular representatives are unique.
- `kineticEnergyCurlIdentityOn` (needs all three Props): curl(δH/δω) = u.

## 3. Named analytic hypotheses (not proved here)

- `DivergenceFreeTestVelocityL2`: BS ε ∈ L² for every DivergenceFree test field ε. Classically BS ε = O(|x|⁻²).
- `VorticityStreamIntegrationByParts ω`: ∃ ψ, `RegularField ψ` ∧ curl ψ = BS ω ∧ ∀ DivergenceFree test fields ε,
  ∫⟨BSω,BSε⟩ = ∫⟨ψ,ε⟩. This is the Newtonian potential plus integration by parts with decay.
- `DivergenceFreeTestDense`: a regular field that is L²-orthogonal to all DivergenceFree test fields is 0.

This repository does not address Navier–Stokes regularity.

## Copyright, license and scope

Copyright 2026 Benjamin Stanley Frohman (ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)). Licensed under the Apache License, Version 2.0; see `LICENSE` and `NOTICE`.

What is proved vs. conditional: Sections 1–2 are proved; Section 3 lists named analytic hypotheses that are not proved here. Every hypothesis is a named `Prop` passed as an explicit argument. Nothing in this repository claims to solve the Clay Millennium problem or global regularity for unmodified 3D Navier–Stokes.

## Citation

Cite this work with [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button).

## License and attribution

This work is licensed under the Apache License 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)). Any use, reproduction, or redistribution, in whole or in part, must retain the NOTICE file and credit Benjamin Stanley Frohman as the author. If you use this work in a publication, please cite it (see [CITATION.cff](CITATION.cff) / the Zenodo DOI).

## Zenodo records: current versions

Zenodo records cited above or linking to this repository, with their concept DOI and the current version on Zenodo. Version DOIs cited elsewhere in this README for a specific earlier version are left as they were.

- Verification Certificate for the Lean 4 Development: r3-biot-savart-stream: concept DOI (all versions) [10.5281/zenodo.23905379](https://doi.org/10.5281/zenodo.23905379); current version v1.0.1.1 (2026-11-02) [10.5281/zenodo.23905424](https://doi.org/10.5281/zenodo.23905424).
