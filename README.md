# Bodineau and Derrida's (2004) Additivity Principle Holds for 3D KMP Heat Flow Between Reservoirs but Fails in Periodic Tubes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/KHWRF.LSLDG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25746690  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25746689

## Abstract

Macroscopic Fluctuation Theory assigns a cost to every rare current in a diffusive conductor. In one dimension the additivity principle of Bodineau and Derrida (2004) reduces this cost to a static minimization. We prove five variational laws in three dimensions. (1) For heat conduction in the Kipnis–Marchioro–Presutti (KMP) model, in a tube of any bounded Lipschitz cross-section between two reservoirs, additivity is exact: for every mean current and every period, the least cost over all time-periodic three-dimensional histories equals the area of the cross-section times the one-dimensional static cost. (2) In a KMP tube that is periodic along its axis and has a piecewise smooth wall, additivity fails. The least static cost of a large current $j$ is $(\theta LD^2/c)\ln|j|+O(1)$, where $L$ is the length, $D$ the diffusivity, $c\rho^2$ the mobility at density $\rho$, and $\theta$ the smallest corner angle of the cross-section ($\pi$ for a smooth wall). Moving droplets that shrink bring the time-dependent cost down to zero, and at constant diffusivity they do so for every mobility $c\rho^\alpha$ with $\alpha>3/2$. A bounded mobility rules this out. (3) For three or more reservoirs without a driving field, and with diffusivity and mobility proportional to one tensor, we prove a nonlinear upper bound on the cost of all terminal currents together, and for bounded mobility also a lower bound. Where a covariance matrix of these currents is defined, it has a lower bound that stays positive in directions in which the scalar thermodynamic uncertainty relation gives only zero. (4) We bound from below the covariance of the dipole moment of the current in curled driving fields, and we prove two-sided bounds on the static cost of a current in anisotropic media whose diffusivity and mobility are not proportional. (5) Among planar cross-sections with insulating walls and equal area, the disk has the largest threshold current for the static linear instability across the tube. Key consequences are tested by three-dimensional Monte Carlo simulations, two-dimensional Langevin simulations, and numerical solutions of the equations.

## Contents

- `paper/three_dimensional_fluctuation_laws_v1.pdf`: the paper (v1, 37 pages).
- `paper/three_dimensional_fluctuation_laws_v1.tex`: its LaTeX source.
- `paper/fig1_multiterminal_enclosures.pdf, paper/fig2_filamentation_szego_log_collapse.pdf, paper/fig3_uv_droplet_and_open_dirichlet.pdf, paper/fig4_curled_drive_and_anisotropic_dual.pdf`: the figures.
- `lean/`: Lean 4.37.1 partial formalization of 17 compared statements concerning portions of Theorems 1–5 of the paper.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 and nanoda checked 17 compared statements concerning portions of Theorems 1–5 of version 1 of the paper, and Comparator matched each proof to its stated Lean declaration. This is a partial formalization (none of the five printed main theorems is proved in full from first-principles 3D PDE admissibility alone): 1 statement (the reduced free-endpoint family in Theorem 2(4c)) is direct in its stated scope and 16 are conditional, with 14 of those conditional declarations taking explicit steps of this paper's own proof as hypotheses. For the open tube between reservoirs in Theorem 2(4a–4b), Lean proves the rate equalities, existence and uniqueness of the minimizing one-dimensional static profile, and asymptotic slopes for the stated insulating-wall classes given the external mixed-boundary nonlinear wall chain rule (without instantiating a separate flat-torus class). See [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md) for all assumptions, declarations, and scope limits.

- Lean 4 source: https://github.com/david44hello/paper_three_dimensional_fluctuation_laws/tree/main/lean (checked with `lake comparator` and `nanoda`).
- Local verification (from `lean/`): `lake build MFT3DLaws RegistryChallenge RegistrySolution && lake env lean PrintAxioms.lean && lake --no-cache comparator`.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean formalization and documentation (`lean/`, `README.md`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_three_dimensional_fluctuation_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_three_dimensional_fluctuation_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:05:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982142** (`2026-12-29 09:42:40 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_three_dimensional_fluctuation_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_three_dimensional_fluctuation_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (22 files in `lean/`, historical snapshot at commit `e15bcc15`) | RFC 3161 (DigiCert): `2026-12-29 12:34:23 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (confirmation pending)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_three_dimensional_fluctuation_laws/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_three_dimensional_fluctuation_laws/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (24 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 17:07:36 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (confirmation pending)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
