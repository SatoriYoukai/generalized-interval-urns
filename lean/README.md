# Conditional negative association for interval urns in Lean 4

The main results are [Urn.conditional_negative_association](Urn/Main.lean)
for counts and [Urn.interval_cna](Urn/Events.lean) for the interval
observations in [the paper](../main.tex).

## Interpretation

The ball and urn types I and J are arbitrary finite types. The row
probabilities in Rows may vanish. A placement is a function from I to J.
Its weight is the product of the probabilities of all its choices.
The active set T determines which balls are counted. Inactive choices
remain in the sum and have total weight one per inactive ball.
A label map L lets us count a ball in an urn determined jointly by its
identity and its choice. The final theorem for counts uses all balls
and returns to the original labels.

The predicate Inc U f requires f(x) ≤ f(y) whenever x ≤ y on U alone.
This enforces both monotonicity and dependence only on U. The predicate
NC expresses the covariance inequality multiplied by the square of the
conditioning mass. It makes sense even at zero mass.

Cutpoints stores the entries from zero through k in each coordinate.
Entries beyond k are unused. The observation code is the greatest
index with cut point at most the count. For a count between zero and m
it lies below k, since the last cut point is m+1. The lemma code_eq
identifies every valid fiber. Upper uses natural-number tuples as
the ambient space. Every increasing event on the finite product of
index ranges extends to this space by clipping each coordinate at its
largest index. The extension preserves its supporting set. The finite
sum joint is the probability of an event together with the prescribed
observations. The conclusion of interval_cna is the inequality of
conditional probabilities with a positive denominator.

## Proof map

- [Basic](Urn/Basic.lean) defines the weighted sums and comparison properties.
- [Deletion](Urn/Deletion.lean) and [Slices](Urn/Slices.lean) prove the
  comparison of two exact layers from interval domination for fewer balls.
- [Layer](Urn/Layer.lean) and [Intervals](Urn/Intervals.lean) recover
  interval domination from layer comparisons.
- [Cov](Urn/Cov.lean) and [Pivot](Urn/Pivot.lean) use conservation to
  select the coordinate for the induction.
- [Step](Urn/Step.lean) and [FM](Urn/FM.lean) prove the binary case.
- [Bridge](Urn/Bridge.lean) refines free urns and recovers the original
  counts. [Main](Urn/Main.lean) completes both inductions.
- [Events](Urn/Events.lean) specializes the result to interval observations.

## Rebuild

[Lean 4.33.1](lean-toolchain), [Mathlib](lakefile.toml) and its
[dependencies](lake-manifest.json) are pinned. With Elan, Git, network
access and GNU Coreutils, run in this directory

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Urn
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) prints definitions, the two theorem statements
and their axiom dependencies. The only expected axioms are propext,
Classical.choice and Quot.sound.
