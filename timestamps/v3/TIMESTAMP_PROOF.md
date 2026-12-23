# Cryptographic Timestamp Proof — paper_non-critical-modular-l-values-algebraic-independence (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_non-critical-modular-l-values-algebraic-independence (v3)`
- **Proof Package Generated:** `2026-12-23 09:57:12 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `52f03963a02223c830dcf1c36e31573276b8601a2c7a01030efcac1817dfcda0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:57:11 UTC** (signed by DigiCert, serial `0x23679403EC6CC40465580D99A6A24B58`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:57 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `non_critical_modular_l_values_v3_frozen.pdf` | 811,534 | `4da60eaa0701b5674c07d6c5677996c1cc54664cacfa07520df03a6abd6cf79c` |
| `non_critical_modular_l_values_v3.tex` | 130,770 | `8895b30217b52e06694ec68ab394f5ac4498dac5fe9789bb63ebc46aefadb5e9` |
| `non_critical_modular_l_values_v3_source.zip` | 40,820 | `4335a8b6ac45fcd470e6cfe636ec5a09a0045b7edf2b752b7e9d56be0040cce6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `52f03963a02223c830dcf1c36e31573276b8601a2c7a01030efcac1817dfcda0`) at **`2026-12-23 09:57:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `non_critical_modular_l_values_v3_frozen.pdf.tsr` certifies `non_critical_modular_l_values_v3_frozen.pdf` (SHA-256 `4da60eaa0701b5674c07d6c5677996c1cc54664cacfa07520df03a6abd6cf79c`) at **`2026-12-23 09:57:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `52f03963a02223c830dcf1c36e31573276b8601a2c7a01030efcac1817dfcda0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:57 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `non_critical_modular_l_values_v3_frozen.pdf.ots` certifies `non_critical_modular_l_values_v3_frozen.pdf` (SHA-256 `4da60eaa0701b5674c07d6c5677996c1cc54664cacfa07520df03a6abd6cf79c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:57 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25560392
- **GitHub:** https://github.com/david44hello/paper_non-critical-modular-l-values-algebraic-independence/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25560392`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_non-critical-modular-l-values-algebraic-independence/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_non-critical-modular-l-values-algebraic-independence`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `non_critical_modular_l_values_v3_frozen.pdf` and `non_critical_modular_l_values_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
