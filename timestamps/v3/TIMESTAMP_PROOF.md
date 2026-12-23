# Cryptographic Timestamp Proof — paper_two-dedekind-zeta-values-arithmetical-equivalence (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_two-dedekind-zeta-values-arithmetical-equivalence (v3)`
- **Proof Package Generated:** `2026-12-23 05:26:39 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `01787257c353363f39c730abf290ab78a48d38351f180061a00511c9659e0943`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:26:33 UTC** (signed by DigiCert, serial `0x3D395962B2ADE73743E67CB8DD91D6F7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981282 at 2026-12-23 07:00:14 UTC** (block hash `000000000000000000007816d911c6c8fb749586ef63d600fa7c667bb5ede590`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `two_dedekind_zeta_values_arithmetical_equivalence_v3_frozen.pdf` | 863,681 | `d42470a3bc2cbe0674e4a8c60fdfc56669a5c44251bc312cf4a29eebf88afe20` |
| `two_dedekind_zeta_values_arithmetical_equivalence_v3.tex` | 123,155 | `5c726115a72f3e8550891025ea58e549183a2792125bc9eec24eb92cb6a08a90` |
| `two_dedekind_zeta_values_arithmetical_equivalence_v3_source.zip` | 35,950 | `9f4ba87080a23cb94d1fcb05d427276e869705d93aad7be7d67bb6c4a41bab0f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `01787257c353363f39c730abf290ab78a48d38351f180061a00511c9659e0943`) at **`2026-12-23 05:26:33 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `two_dedekind_zeta_values_arithmetical_equivalence_v3_frozen.pdf.tsr` certifies `two_dedekind_zeta_values_arithmetical_equivalence_v3_frozen.pdf` (SHA-256 `d42470a3bc2cbe0674e4a8c60fdfc56669a5c44251bc312cf4a29eebf88afe20`) at **`2026-12-23 05:26:33 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `01787257c353363f39c730abf290ab78a48d38351f180061a00511c9659e0943`) — **Confirmed in Bitcoin block #981282 at `2026-12-23 07:00:14 UTC`** (block `000000000000000000007816d911c6c8fb749586ef63d600fa7c667bb5ede590`).
- **OpenTimestamps (`.ots`):** `two_dedekind_zeta_values_arithmetical_equivalence_v3_frozen.pdf.ots` certifies `two_dedekind_zeta_values_arithmetical_equivalence_v3_frozen.pdf` (SHA-256 `d42470a3bc2cbe0674e4a8c60fdfc56669a5c44251bc312cf4a29eebf88afe20`) — **Confirmed in Bitcoin block #981282 at `2026-12-23 07:00:14 UTC`** (block `000000000000000000007816d911c6c8fb749586ef63d600fa7c667bb5ede590`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25454582
- **GitHub:** https://github.com/david44hello/paper_two-dedekind-zeta-values-arithmetical-equivalence/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25454582`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_two-dedekind-zeta-values-arithmetical-equivalence/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_two-dedekind-zeta-values-arithmetical-equivalence`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_two-dedekind-zeta-values-arithmetical-equivalence (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `two_dedekind_zeta_values_arithmetical_equivalence_v3_frozen.pdf` and `two_dedekind_zeta_values_arithmetical_equivalence_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
