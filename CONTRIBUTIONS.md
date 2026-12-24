# Research contributions and status

**Tyler Mills** directed the investigation and is the sole author responsible for the preprint.

## Acknowledgment

I thank **Lumen**, the ChatGPT research assistant, for developing the real and complex classification argument in Section 2, checking the contribution at the central binomial coefficient in the example at the end of Section 5, and helping write the paper and the accompanying documentation.

## Use of AI

OpenAI assistants contributed to the construction, proofs, Lean formalization, computations and exposition. An initial investigation found a way of encoding additive sets in the coefficients of a polynomial. A separate reconstruction shifted the indices in the construction and refined the degree bound. The formalization uses this shifted construction.

The formal proof and the examples serve different purposes. The [Lean statements](GateLean/SemanticAudit.lean) concern every cofinite additive set of positive integers. The [Python program](examples/check.py) makes the polynomial concrete in small cases and checks the resulting coefficients by integer arithmetic.

## Review status

The preprint has not undergone external peer review. The [formalization guide](FORMALIZATION.md) distinguishes the checked statements from their consequences. The [verification record](VERIFICATION.md) distinguishes the original compiler and kernel runs from the checks performed during release preparation.
