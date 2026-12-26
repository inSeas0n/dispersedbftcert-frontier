<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="DispersedBftCert v1.0.0: Pure-Init Lean 4.37.0 Verification of DispersedBFT Primary-Backup Consensus (arXiv:2611.24833)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core v1.8.0`](https://doi.org/10.5281/zenodo.25642332) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# DispersedBftCert: Pure-`Init` Lean `4.37.0` Verification of DispersedBFT (`arXiv:2611.24833`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![ConstellationCore v1.8.0](https://img.shields.io/badge/ConstellationCore-v1.8.0%20(8%2F13%20Pillars)-0D7A44)](artifacts/constellation_core_pin.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-128%2F128%20(r%3D1.0)-7C3AED)](artifacts/parity_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-1.0430%25-C5221F)](docs/TRUSTED_BASE.md)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and stdlib-only Python exact-rational / outward-interval reference engine for **Nancy Kansal, Celine Sana, and Jelle Hellings ([`arXiv:2611.24833`](https://arxiv.org/abs/2611.24833))**, *"DispersedBFT: Bottleneck-Free Primary-Backup Consensus using Dispersed Replication"* (McMaster University, 2026-11-18).

Consumes verbatim vendored **`ConstellationCore v1.8.0`** (DOI [`10.5281/zenodo.25642332`](https://doi.org/10.5281/zenodo.25642332)) across **`8 / 13` pillars** (`Consensus`, `Protocol`, `RatQ`, `LinAlg`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `53` canon refs, `0` duplicates, `PIN_VERIFIED`) certifying `P1`–`P5`, `8 / 8` `BugCert`s (`B01`–`B08`), `8 / 8` failing `lean/neg/` controls, `128 / 128` golden vectors (`r = 1.0`, `0.0` drift), `4 / 4` red-team suites (`RT1`–`RT4`), and a read-only Channel-1 Connectome BFT audit.

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Tower** | **86 / 86** Lake jobs (`26` positive modules: `25` owned + `1` vendored `Core v1.8.0`), **125** audited project public theorems (`76 []`, `49 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) | `cd lean && lake build` · [`VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar Comparator** | **48** anonymous headline `example`s, **48** `#guard_msgs` pins (`18 []`, `30 [propext]`), exact LF `file_sha256` lock across `29` Lean & Lake files (`lake_dir = "lean"`, `enable_nanoda = true`) | [`comparator.json`](comparator.json) · [`Challenge.lean`](lean/Challenge.lean) |
| **Golden Parity** | **128 / 128** balanced vectors (`8` × `16`, `816` exact checks) via `WireJson` vs. stdlib-only `python/dispersedbft_engine.py` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) | [`parity_receipt.json`](artifacts/parity_receipt.json) · [`dispersedbft_engine.py`](python/dispersedbft_engine.py) |
| **Red-Team & Channel-1** | **4 / 4** `RT1`–`RT4` (`1,400` quorum + `420` dark + `500` VC trials, `57/57` Merkle rejects, `8/8` BugCerts + float64 mirage caught); live RO Channel-1 (`76` ops = `9,728` B, `27.95×` egress cut at `n = 43`, `45/45` Merkle rejects, `0` writes, `0 B` GPU) | [`redteam_receipt.json`](artifacts/redteam_receipt.json) · [`channel1_bft_audit.json`](artifacts/channel1_bft_audit.json) |
| **Anti-Goodhart TCB** | **Tier-1:** `55` LOC (**`1.0430%`** `<= 5%` of `5,273` project LOC) · **Tier-2:** `700` · **Proofs:** `2,501` · **Host:** `2,017` · **Vendor (`5,169`):** excluded (`10,442` full-repo, `0.5267%`, `0`-LOC delta vs. `rc`) | [`TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Controls & Tests** | **8 / 8** `BugCert`s (`B01`–`B08`); **8 / 8** `lean/neg/neg_01..08_*.lean` refutations (`rc = 1`); **8 / 8** `trust_audit` self-tests; **12 / 12** pytest; `0` `ruff`/`ty`; `rc reuse-audit` `PIN_VERIFIED` | [`verify_all.py`](scripts/verify_all.py) · [`verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/DispersedBftCert/`)

| Pillar | Lean Module | Certified Theorems & Sharpness Witnesses (`arXiv:2611.24833`) | Theorems (`[]`/`[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/DispersedBftCert/Spec/SecuritySpec.lean) | `10` declarative Tier-1 `Prop` specs (`55` LOC, `1.0430%`, `0` orphaned, `0` `ite`) | Spec (`0`) |
| **Core** | [`Core.lean`](lean/DispersedBftCert/Core.lean) | Exact `Nat` ceiling `dbCeilDiv`, `Fin` bitset pigeonhole, `RatQ`/`sumFinRatQ`, `dbftOutwardLeGate_sound` | `26` (`9`/`17`) |
| **P1** | [`DispersalAndBandwidth.lean`](lean/DispersedBftCert/Proofs/DispersalAndBandwidth.lean) | Optimal $`(n-1 : n-f-1)`$ IDA $`\le \frac{3}{2}\lVert\mu\rVert`$ iff $`n > 3f`$, ceiling & PBFT egress (`Ex. 1`), Remark 1 RS rotation bijection & fairness, `W5`/`W8` | `13` (`2`/`11`) |
| **P2** | [`NormalCaseConsensus.lean`](lean/DispersedBftCert/Proofs/NormalCaseConsensus.lean) | BFT quorum intersection $`\ge n-3f \ge 1`$, `Consensus.election_safety`, `Theorem 2` (`DBFT-ds`/`mp`), `Theorem 3`, `Theorem 4` (`thm:commit_inv`), `W1`/`W2` | `8` (`2`/`6`) |
| **P3** | [`CheckpointRecovery.lean`](lean/DispersedBftCert/Proofs/CheckpointRecovery.lean) | `Example 2` dark replicas ($`\lvert G\rvert \le f`$), `Theorem 5` (`thm:outofdark`) $`f+1`$ `CheckPoint` & `Inform` witnesses, `W3`/`W4` | `7` (`3`/`4`) |
| **P4** | [`ViewChangeRecovery.lean`](lean/DispersedBftCert/Proofs/ViewChangeRecovery.lean) | Failure amp/sync, Reqs. 1–4 (`CertComb`), `Corollaries 1–2`, inductive `Theorem 7` (`Invariant 6`) over `Protocol.TransSys` + `EpochMono`, `W6`/`W7` | `14` (`7`/`7`) |
| **P5** | [`CompositionalSafety.lean`](lean/DispersedBftCert/Proofs/CompositionalSafety.lean) + [`All.lean`](lean/DispersedBftCert/BugInjection/All.lean) | `Theorem 8` (`thm:consistency` + `log_matching_prefix`), `Theorem 9` (`Def. 1`), Dual-TCB, `PairwiseWitness` `W1`–`W8`, `WireJson`, `8/8` `BugCert`s | `55` (`51`/`4`) |
| **Root** | [`DispersedBftCert.lean`](lean/DispersedBftCert.lean) | `WireJson` LF-hygiene re-export & unified capstone `dispersedbftcert_frontier_complete_pack` | `2` (`2`/`0`) |

## Quick Local Verification (`0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict
python -B python/redteam_suite.py --strict
python -B scripts/channel1_connectome_bft_audit.py --read-only
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
pytest tests/ -v -p no:cacheprovider; ruff check --no-cache python/ scripts/ tests/; ty check
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Assistance:** Developed with **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, `BugCert`s, parity checks, and kernel replays are machine-verified.
- **Licenses:** Code [`MIT`](LICENSE) · Data [`CC0-1.0`](LICENSE-DATA-CC0) · Docs [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Nancy Kansal, Celine Sana, Jelle Hellings, McMaster University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
