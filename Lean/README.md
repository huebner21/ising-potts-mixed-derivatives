# Lean companion for mixed Potts pressure derivatives

**Scope.** The formal proof gives a criterion for algebraic independence of power series. It also checks discrete perimeter estimates and transfer of linear independence by specialization. The proof that the actual Potts derivatives meet all hypotheses is in the manuscript. A reader should distinguish this criterion from a full formalization of the physical theorem.

## How to reproduce

Install Elan and Git. From this directory use the pinned Lean 4.29.0 and Mathlib v4.29.0 project.

```sh
lake exe cache get
lake build
lake env lean Audit.lean > audit.actual
diff -u axioms.txt audit.actual
```

The cache command avoids building Mathlib from source. The first run requires access to the pinned dependencies or an existing package cache. The local check used the Lean 4.29.0 executable directly, with cached dependencies at the Mathlib revision in the manifest. The dependency list in [axioms.txt](axioms.txt) records the results of [Audit.lean](Audit.lean).

## What the proof checks

1. [JetTaylor.lean](JetTaylor.lean) treats an arbitrary polynomial in finitely many variables over a commutative ring. It proves an exact first variation with a quadratic remainder. In a characteristic-zero domain every variable occurring in a minimal nonzero relation contributes a nonvanishing evaluated partial derivative.
2. [JetTruncation.lean](JetTruncation.lean) truncates only the chosen series. The theorem `linearization` extracts the coefficient at cost \(S+h\) with \(h<S\), proving that the quadratic remainder disappears and that only the cost-\(S\) coefficient of each chosen series contributes. The least joint cost \(h\) of the evaluated partials exists by `firstCost`.
3. [PottsMixed.lean](PottsMixed.lean) proves `criterion` for an arbitrary, possibly infinite indexed family. The coefficient map must be injective. For each nonempty finite set of occurring variables the predicate `ProfileSeparation` requires a leading group and additive coefficient tests on a common sequence of costs. Each fixed test eventually vanishes on the clipped polynomial. For each nonzero vector of weights on the group, one fixed test detects its leading combination at arbitrarily large costs on that sequence. These hypotheses contradict a minimal relation by `noRelation`.
4. [ExtremalCost.lean](ExtremalCost.lean) derives the exact extremal volume and linear deficit on a cube with a smaller layer from monotonicity, the face recurrence, the cube value and the lower-dimensional power bound. In this file \(k=d-2\), \(c=2(k+1)\). The theorem `tiedGap` quantifies the deficit of a competing scale \(a/b\), given a rational budget slack \(U/D\) and margin \(P/Q\). The chosen margin must exceed one for a strict proportional loss. The file also iterates the two-piece boundary saving to exclude products and proves the planar estimate for large selected factors.
5. [JetSpecialize.lean](JetSpecialize.lean) transfers independence of coefficient columns by choosing a finite invertible minor, assuming injectivity on the smaller coefficient ring. It includes arbitrary column sets and a generic version for countably many columns, assuming a countable zero set for every nonzero scalar coefficient.

The discrete lemmas and the specialization theorem are separate results. They are not wired into the abstract criterion as a proof of the concrete Potts case. The cluster expansion, identification of its coefficients, geometric isoperimetry, real-scale projection, full degree estimates over all products, eventual noncancellation of the profiles, transcendence inputs for exponential evaluation and analytic continuation remain paper arguments.
