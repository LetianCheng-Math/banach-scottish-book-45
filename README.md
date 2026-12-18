# A discontinuous product of four endomorphisms

**Letian Cheng** · Research draft · 18 December 2026

[Four-page paper](paper.pdf) · [Lean proof](Banach45.lean) · [Proof checks and prior work](NOTES.md) · [LaTeX source](paper.tex)

Stefan Banach's [Problem 45 in the Scottish Book](https://www.osti.gov/servlets/purl/7218289#page=19) asks whether a product of finitely many group homomorphisms must be continuous if the product belongs to a Baire class. The group is a complete nonabelian metric group. The question places the regularity assumption on the product alone.

## A proposed negative answer

Four endomorphisms suffice. Their pointwise product is a limit of continuous maps and is discontinuous. The example uses a **nonseparable** group. The [positive result for Polish groups](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/FormalConjectures/ScottishBook/45.lean) has a separability hypothesis and is compatible with the counterexample.

The construction translates a binary function, reads its value at zero by a commutator, and expands the commutator into four homomorphisms. On one fixed group this produces a test for membership in any Borel subset of the Cantor group that omits zero. Testing for one nonzero point gives the required jump.

* The paper takes four idempotent endomorphisms of a locally compact, locally finite group of exponent four and derived length three.
* Three factors always give a continuous product on this group under the same Baire-class assumption. The paper gives a proof under a more general condition on the last factor. The global three-factor question is outside this claim.
* The example is locally constant off one closed slice and discontinuous at every point of that slice. It also answers [Plichko and Zagorodnyuk's Question 2](https://doi.org/10.1006/jmaa.1997.5826) on isotropy in the negative.

## What Lean checks

`Banach45.counterexample` formalizes the full negative answer to Problem 45 with a larger discrete permutation group. It constructs the complete metric group, establishes noncommutativity, and exhibits four endomorphisms whose product is a discontinuous pointwise limit of continuous self-maps. The stronger structure theorem, the three-factor result and the application to isotropy are proved in the paper. The draft has not undergone independent expert review.

## Reproduce the checks

The toolchain and Mathlib revision are pinned. With Lean and Lake installed, run

```sh
lake update
lake exe cache get
lake build Banach45
lake env leanchecker --fresh Banach45
```

The source prints the axioms of the final theorem. The expected list is `propext`, `Classical.choice`, `Quot.sound`. See the [verification record](NOTES.md#kernel-check) for the local build.

For the typeset paper, run `python build_pdf.py` with pdfLaTeX, the TeX Gyre Termes fonts, pypdf and ReportLab. The script runs LaTeX twice and adds the running footer.
