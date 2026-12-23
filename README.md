# One Proper-Motion Direction Breaks the Galaxy Dark-Matter Mass–Anisotropy Degeneracy

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/UVMSE.DSRBP  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550609  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25184681  
**Preprint (Hexagon):** https://hexagonmath.org/2612.02003

## Abstract

Can higher-order line-of-sight (LOS) velocity moments, multiple tracer populations, phase-space positivity, or partial proper motions break the spherical mass–anisotropy degeneracy? On perturbative Plummer neighborhoods, we prove five sharp theorems. First, for any order $2K \ge 2$ and $J \ge 1$ tracers, strictly positive Fricke equilibria match all surface brightnesses and LOS moments through $2K$ while varying interior gravity freely. Second, LOS-only minimax force error over $C^s$ halos is $\Theta(\min\{J, \log(1/\epsilon)\}^{-s})$ at error $\epsilon$ (or $\Theta(\min\{J, \log n\}^{-s})$ with $n$ stars), leaving a fixed-$J$ floor. Third, uniform $o(L^{2-\gamma})$ angular-momentum regularity sharply forbids core-vs-$r^{-\gamma}$-cusp matching ($0 < \gamma < 2$); at $\gamma = 1$, an exact Plummer galaxy hides a $1/r$ cusp enclosing $11.7\times$ more inner mass. Fourth and fifth, adding one proper-motion direction (radial weight $\theta \in [0, 1]$) gives closed-form Volterra inversion (algebraic at Cartesian $\theta = 1/2$) and minimax error $\Theta(h^s)$ where $h^{s+3/2}(\theta + h) = \epsilon$ (or $h^{s+2}(\theta + h) = (\log n / n)^{1/2}$ for randomized $n$-star channels), beating tangential astrometry by one derivative.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_galaxy-astrometry-mass-anisotropy/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). The one checked statement (steps behind Theorems 1–5, for functions with stated regularity and decay that obey the radial Jeans equation and, in two clauses, the first identity in equation 11, which the same Lean files also prove) is proved unconditionally using only Lean's three standard axioms. Theorems 1–5 are not formalized as stated.

## Contents

- `galaxy_astrometry_mass_anisotropy_v3.pdf` — preprint PDF (`v3`, 22 pages)
- `galaxy_astrometry_mass_anisotropy_v3.tex` — LaTeX source (`v3`, compiles with `pdflatex`)
- `paper_S024_v1.04_129af366.pdf` — First version (`v1.04`, 22 pages).
- `paper_S024_v1.04.tex` — LaTeX source of `v1.04`.
- `stellar-astrometry-cusp-replay-v2.tar.gz` — Self-contained offline CPU verification archive (exact integer bivariate Bernstein positivity certificates, 120-bit outward-rounded interval ODE checks, and synthetic-survey experiments; `57/57` checksums verified).
- `SHA256SUMS.txt` — SHA-256 digests of all archived files.

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:26:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
