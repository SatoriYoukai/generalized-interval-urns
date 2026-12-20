# Conditional negative association for generalized interval urn measures

Siyuan Li

The [paper](main.pdf) and its [LaTeX source](main.tex) give affirmative
answers to the interval and threshold questions of
[Kahn and Neiman, Question 13](https://arxiv.org/pdf/1001.0610v1#page=16)
and [Chan, Question 7.1](https://arxiv.org/pdf/2509.06273v1#page=16).

Throw labelled balls independently, allowing a different distribution
for each ball. Restrict the counts in any subset of urns to integer
intervals, assuming positive probability. Increasing functions on disjoint
sets of the remaining counts have nonpositive covariance. This also
holds for events expressed in terms of interval indices.

## Proof

Mark one ball in an urn with a given count and compare the remaining
balls with those in a lower count layer. This shows how conditional
means change as interval endpoints increase. An increasing test has
nonpositive covariance with every count outside its supporting set,
including the restricted counts. The fixed total number of balls
therefore gives a coordinate inside the set with nonnegative covariance.
After splitting the free urns by ball identity, conditioning on that
binary coordinate gives an induction.

The proof leaves the separate grouped-indicator and normalized
matching questions 16 and 17 of Kahn and Neiman open here.

## Verification

The [Lean project](lean/README.md) proves both the count inequality in
[Urn.conditional_negative_association](lean/Urn/Main.lean) and the
conditional event inequality in [Urn.interval_cna](lean/Urn/Events.lean).

With GNU Coreutils, pdfLaTeX with the AMS packages, geometry and
hyperref, Elan, Git and network access, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Urn
lake env lean Audit.lean
~~~

A fresh PDF may have different metadata. The [audit](lean/Audit.lean)
prints the definitions, theorem statements and axiom dependencies.

## AI disclosure

Siyuan Li set the research goals and acceptance criteria.
OpenAI Codex with GPT models developed all proofs, wrote the manuscript
and the Lean code, and conducted the internal reviews.
There has been no independent human verification.
