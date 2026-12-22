# Verification and scope

## What the formal theorem says

Read [the two exported statements](GateLean/SemanticAudit.lean) first. The set is a predicate on natural numbers. Zero is excluded explicitly. The polynomial is chosen once, before quantification over all exponents. Strict positivity includes every degree from zero to the degree of the power.

| Paper | Lean entry point or source |
| --- | --- |
| Theorem 1, arbitrary cofinite additive set | `GateLean.universal_positive_powers` |
| Theorem 1, largest gap given, including bounds and negative indices | `GateLean.shifted_positive_powers` |
| No gaps | [`GateLean.full_gate`](GateLean/Universality.lean) |
| Construction | [Defs](GateLean/Defs.lean), [Weights](GateLean/Weights.lean), [Degree](GateLean/Degree.lean) |
| Binomial estimates | [Pure](GateLean/Pure.lean), [Cancel](GateLean/Cancel.lean), [Mixed](GateLean/Mixed.lean) |
| Positive and negative coefficients | [Pass](GateLean/Pass.lean), [Gap](GateLean/Gap.lean), [Universality](GateLean/Universality.lean) |

The paper reorganizes the estimates. Agreement is at the level of the construction and the theorem statements. The classification in Corollary 2 and the sharp degree-five example in Section 6 are outside the formalization.

## Three checks with different purposes

Run commands from the repository root. Python 3.10 or later is sufficient for the first two.

1. `python3 verify.py` compares the files with [SHA3-256SUMS.txt](SHA3-256SUMS.txt), then checks the historical module hashes, version pins, module list and axiom reports. This detects accidental changes. An unsigned manifest cannot establish authorship.
2. `python3 verify.py --examples` also recomputes the [integer tests](examples/check.py) and compares [their output](verification/examples.txt). This checks every valid gap set contained in {1, 2, 3} through exponent $2F+1$, using exponent one for the empty set. It checks a carry into the central binomial coefficient at $F=r=5$, the quartic and the quintic. The tests use integer arithmetic and a coefficient recurrence, with direct convolution cross-checks. They illustrate the proof on finite inputs.
3. For a fresh formal check, use a clean checkout with Lean's `elan` toolchain manager, Lake and Git on the path. The commands below fetch public dependencies and use the pinned toolchain. Keep `lake-manifest.json` unchanged.

```sh
lake exe cache get
python3 verify.py --lean
```

The final command runs `lake build GateLean`, checks the umbrella file with warnings treated as errors, then runs [Replay.lean](Replay.lean) on [order.txt](order.txt) and all six targets. It exits unsuccessfully if Lake is missing. The replay imports the eight public modules listed in `Defs.lean` into a separate environment, rejects local axioms and unsafe or partial declarations, and submits the local declarations together to the Lean kernel. It traverses the resulting expressions to report dependencies. It uses the same Lean kernel and trusts the imported library.

## Evidence supplied

The original [compiler record](verification/build.txt) and [joint replay](verification/replay.txt) are preserved verbatim. The original build used the Lean compiler directly on Windows with no prebuilt local project objects, reusing the public dependency builds. It used Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The replay accepted 266 distinct declarations across 16 modules, including 242 theorem records. Generated declarations are included. Each of the six named targets depends on exactly `propext`, `Classical.choice` and `Quot.sound`.

**Windows note.** A separate grouped `leanchecker -v GateLean` run exited with code 3221225477. Checking the modules individually succeeded, as did the joint kernel replay above.

The release check matched all 16 sources to the archived compiler record and reran the examples. The Lake procedure has yet to be exercised in a fresh environment with Lean installed.

## Typesetting

The supplied [vector figure](signs.pdf) is sufficient. With a standard TeX Live installation, run the following command twice.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

Optional figure regeneration uses `python3 examples/figure.py` with ReportLab 4.4.10. Rebuilding the PDFs may change their bytes across environments. Verify the distributed files before rebuilding them.
