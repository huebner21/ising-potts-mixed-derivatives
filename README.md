# Algebraic independence of mixed derivatives of Ising and Potts pressures

K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527)

[Read the paper](Paper/main.pdf) · [LaTeX source](Paper/main.tex) · [Lean 4 proofs and build guide](Lean/README.md) · [Axiom audit](Lean/axioms.txt)

Can magnetization, susceptibility and finitely many higher field derivatives determine the bond energy through a polynomial equation valid throughout a field interval? The paper rules out such an equation in a class of ferromagnetic Ising systems, even when the polynomial can use data from other dimensions. A joint independence theorem for Potts pressures and their mixed derivatives gives the obstruction.

For a common reduced coupling K > 0, the result applies whenever exp(−2K) is transcendental. Only countably many positive couplings can fail that test. The paper addresses identities of functions on open intervals. The value and arithmetic nature of the zero-field cubic critical coupling remain open.

## Reproduction

Run the following command three times inside `Paper/` with a current TeX Live installation.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

The [Lean guide](Lean/README.md) specifies Lean 4.29.0, the Mathlib revision and the audit procedure. The formalized results cover an abstract independence criterion, truncation, parts of the discrete estimates and specialization. The mathematical verification that the lattice models satisfy the hypotheses is in the paper.

## Attribution and reuse

See the [authorship and AI disclosure](NOTICE.md) and [license terms](LICENSE.md). The paper and documentation are available under CC BY 4.0. Original code is available under Apache 2.0.
