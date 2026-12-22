# Third-party software and typesetting

| Component | Use |
| --- | --- |
| [Lean and Lake](https://github.com/leanprover/lean4) | The compiler, kernel and build system are pinned in [lean-toolchain](lean-toolchain). |
| [Mathlib](https://github.com/leanprover-community/mathlib4) and its dependencies | The [Lake manifest](lake-manifest.json) gives the source repositories and all nine package revisions. |
| [Python](https://www.python.org/) | The release verifier and examples use the Python standard library. |
| [TeX Live](https://tug.org/texlive/) | pdfLaTeX typesets [the paper](paper.tex). |
| [ReportLab](https://www.reportlab.com/) | The optional [figure generator](examples/figure.py) uses ReportLab 4.4.10 and the Bitstream Vera Sans fonts distributed with it. |

[The coefficient diagram](examples/signs.png) is a raster rendering of the [vector figure](signs.pdf) used in the paper. Both depict exact integer coefficients computed by multiplying the quartic.

See [the verification instructions](VERIFICATION.md) for the tools needed for each check. The repository includes source code and records of the proof checks. It does not bundle the Lean toolchain or compiled Mathlib dependencies.
