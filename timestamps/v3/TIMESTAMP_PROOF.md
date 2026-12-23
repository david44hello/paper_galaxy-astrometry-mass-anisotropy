# Cryptographic Timestamp Proof — paper_galaxy-astrometry-mass-anisotropy (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_galaxy-astrometry-mass-anisotropy (v3)`
- **Proof Package Generated:** `2026-12-23 03:26:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `59f2678f8bc70c2f97327381b894bb6198ad3326272aaf9ac49fafa042598b28`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:26:15 UTC** (signed by DigiCert, serial `0x03D622E8D4B3B1058A7D43B0E4854243`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:26 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `galaxy_astrometry_mass_anisotropy_v3_frozen.pdf` | 640,736 | `2c957d07ead864b69360197c7e51033b51f1db222ee992734552965e6e3c96cd` |
| `galaxy_astrometry_mass_anisotropy_v3.tex` | 113,604 | `e0504aff9e1edae790b16b1a723bcd9e1fc59df4f33d1cb4f1b8e6356fa28692` |
| `galaxy_astrometry_mass_anisotropy_v3_source.zip` | 39,345 | `6dd1f8b384f82c1e37ce70a63c7f3d80bc3bd2a7e859c2a688098ba15fb529ea` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `59f2678f8bc70c2f97327381b894bb6198ad3326272aaf9ac49fafa042598b28`) at **`2026-12-23 03:26:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `galaxy_astrometry_mass_anisotropy_v3_frozen.pdf.tsr` certifies `galaxy_astrometry_mass_anisotropy_v3_frozen.pdf` (SHA-256 `2c957d07ead864b69360197c7e51033b51f1db222ee992734552965e6e3c96cd`) at **`2026-12-23 03:26:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `59f2678f8bc70c2f97327381b894bb6198ad3326272aaf9ac49fafa042598b28`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `galaxy_astrometry_mass_anisotropy_v3_frozen.pdf.ots` certifies `galaxy_astrometry_mass_anisotropy_v3_frozen.pdf` (SHA-256 `2c957d07ead864b69360197c7e51033b51f1db222ee992734552965e6e3c96cd`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550609
- **GitHub:** https://github.com/david44hello/paper_galaxy-astrometry-mass-anisotropy/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550609`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_galaxy-astrometry-mass-anisotropy/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_galaxy-astrometry-mass-anisotropy`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_galaxy-astrometry-mass-anisotropy (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `galaxy_astrometry_mass_anisotropy_v3_frozen.pdf` and `galaxy_astrometry_mass_anisotropy_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
