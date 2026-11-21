# KernelChallenge

Lean 4 proofs from team LKC01-T00316 (Joseph S. Farland) in Stage 1 of the
[SAIR Lean Kernel Challenge](https://github.com/SAIRcompetition/lean-kernel-challenge)
(Lean FRO and the SAIR Foundation, September to November 2026), together with the core Lean
library of theorems the team proved along the way.

Everything here is machine-checked by Lean 4 and uses only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. The project builds on Lean v4.35.0-rc2 with the
module system and Mathlib v4.35.0-rc2, the minimum toolchain of the
[Palomar registry](https://palomar-registry.org/).

## Contents

| Folder | What it holds |
|---|---|
| `Library/` | Core Lean library (no Mathlib): `SubresLib`, `ArithLib`, `LaneLib`, `CALib`, `SigmaLib`, `Kron`, `Chains` |
| `Entries/<Problem>/` | The eight competition entries, ported to Lean v4.35.0-rc2 (`Submission.lean`) with the organizers' specification (`Spec.lean`) |
| `Checks/` | Exposure and kernel checks for each entry (see below) |
| `repro/` | Reproducibility kit: the organizers' judge on the original files, callgrind counts of the judged check, and the probes behind our bug reports |
| `original/<problem>/` | The entries exactly as submitted, byte for byte (Lean v4.33.1), and the organizers' specifications, stored as `.lean.orig` so that Lean tooling skips them |

## The entries

Each entry defines `Submission.impl` and proves `Submission.impl_correct`: `impl` equals the
organizers' specification on every input. The competition measured the cost of checking
`impl` on judged inputs in the Lean kernel.

| Problem | File (md5 of the submitted file) | Main idea |
|---|---|---|
| fib | `1ebccdacefd57858d04748bc97d91153` | Lucas-type doubling chains with a fixed-offset carry and two-op lane reads |
| mertens | `a0e91ddb03c650eab792025db3627b0d` | One packed residue of a signed sum of floors, decoded by a recursor chain |
| partition | `ba8adbde295a24b1952fe8a84f33f461` | p(n) read as the top digit of one power modulo a truncated Euler product |
| primecount | `2feb0bb72626affebb9040d918003e42` | Reverse wheel-6 inclusion-exclusion in 52 packed lanes |
| sha256 | `13680a417b4787d0e0563b4f5758d01f` | A packed SHA-256 round with a ring schedule |
| polydisc | `193d3b86d955716d324090c5c16fe54c` | Polynomial discriminants by evaluation-point subresultant chains in a 2-adic band |
| ca-rule110 | `528bf3a11e228e95a5d453988d99ee50` | Rule 110 steps as multiply-and-mask on packed slots, multi-step frames |
| permanent | `fd9ecda5223ce3dbc770017bc8b74228` | Seeded 0/1 permanents by packed lane programs over row orders |

The mathematics behind these designs (operation counts, lower bounds in stated models, and
measured cost laws of the Lean kernel) is recorded in the team's research dossier.

## The library

| Module | Contents | Ledger |
|---|---|---|
| `SubresLib` | Integer determinants, multiplicativity, subresultants, Sylvester's identity with no nonzero hypotheses, the structure theorem for defective chains, the polydisc corollary | R-001 |
| `ArithLib` | One-division inverse lifts for any modulus, sums of periodic sequences by one division | R-015, R-016, R-002 |
| `LaneLib` | Lane arithmetic for add-rotate-xor inside big integers, with an exact carry-containment condition | R-018 |
| `CALib` | Cellular automata on packed rows: bit gathering by reduction mod 2^M - 1 (with its converse), exactness windows of local rules (and the bounded form for every elementary rule), packed arithmetic progressions | R-024 to R-026 |
| `SigmaLib` | Five-operation SHA-256 sigma functions | R-029 |
| `Kron` | The mask-free Kronecker permanent for any matrix of naturals under a row-sum bound | R-006 |
| `Chains` | Exact division and the determinant formula for normal subresultant chains | R-001 |

`SubresLib/Axioms.lean`, `ArithLib/Axioms.lean` and `SigmaLib/Axioms.lean` print the axioms of
the main theorems.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```bash
lake exe cache get
lake build
```

The large entries (polydisc, permanent) need about 4 GB of memory and several minutes each.

## The port to Lean v4.35.0-rc2

The entries were written and judged on Lean v4.33.1. The port changed no statement and no
definition that `impl` uses:

- every file is a `module`; metaprogram helpers used by elaborators are marked `meta`;
- definitions that elaborators add with `addDecl` carry `forceExpose := true`, so importers see them as definitions;
- deprecated lemma names were replaced by lemmas with the same statement (`if_pos` by `ite_eq_left` and similar).

For each entry the term of `Submission.impl` and of every constant it reaches was compared
between the v4.33.1 and v4.35.0-rc2 builds, and the statement of `impl_correct` was compared.
They agree, with one exception that comes from the toolchain, not from an edit: in polydisc,
seven helper constants of the organizers' unchanged `Spec.lean` differ only in the `BEq Int`
instance behind `==`, which v4.35.0-rc2 resolves through a different path. The kernel cost
figures quoted for the entries were measured on v4.33.1.

`Checks/` holds two checks per entry, built by `lake build Checks` (and by CI):

- `Checks/Exposure/<Problem>.lean` walks `Submission.impl` from an importing module and fails if
  any definition of the entry is exported as an axiom (a missing `forceExpose` passes the build
  and `#print axioms`, but not this check);
- `Checks/Kernel/<Problem>.lean` proves `Submission.impl n = v` by `Eq.refl` in the kernel, the
  form the competition judge used, for sample inputs in the judged ranges.

The port was verified by a separate Claude seat that wrote none of it: a fresh build, a
token-level review of every change, the elaborated statements and the terms reachable from
`impl` compared across both toolchains, an axiom collector over every library theorem, and
planted errors that make the build fail.

Note: `Chains.Exact` and `SubresLib` define some of the same top-level names, so they cannot be
imported into one file.

## Credits and AI assistance

This work was done with Claude (Anthropic), an AI model, which wrote and checked most of the
Lean code, ran the computations and searched the literature. Several entry designs started from
answers by ChatGPT (OpenAI) that the team reviewed, measured and proved: partition (the top-digit
readout), primecount (the compact wheel-6 layout), mertens (the final decoder), polydisc
(metaprogram rewrites proved equal to the original), permanent (the base lane programs) and
sha256 (the ring schedule and the signed round). Joseph S. Farland chose the problems, directed
the work and is responsible for its content.

## License

Apache License 2.0 (see `LICENSE`). The files `Entries/*/Spec.lean` and `original/*/Spec.lean.orig`
are the competition organizers' specifications, from
[SAIRcompetition/lean-kernel-challenge](https://github.com/SAIRcompetition/lean-kernel-challenge),
also under the Apache License 2.0; see `NOTICE`.
