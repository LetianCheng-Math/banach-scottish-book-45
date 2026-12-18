# Scope and verification

## Question and date

Stefan Banach contributed Problem 45 to the original Scottish Book. The [preface to Ulam's translation](https://mathshistory.st-andrews.ac.uk/HistTopics/Scottish_Book/) dates the notebook to 1935–1941. No separate date accompanies Problem 45 in the [Los Alamos text, printed page 13](https://www.osti.gov/servlets/purl/7218289#page=19). The date immediately above the entry belongs to the addendum to Problem 44. See also [Mauldin, second edition](https://doi.org/10.1007/978-3-319-22897-6), pp. 123–124.

The statement concerns arbitrary complete nonabelian metric groups. We use “multiplicative operation” to mean an abstract endomorphism. Our product is of Baire class one in the sequential sense, so there is no need to infer a Baire class from measurability on a nonseparable space.

[Plichko and Zagorodnyuk (1998)](https://doi.org/10.1006/jmaa.1997.5826) restated Problem 45 and posed Question 2 on p. 487. Their Definition 1, pp. 478–479, rules out a discontinuous isotropic map with even one point of continuity. The singleton construction has many such points. On each closed perfect subset the relative boundary of the exceptional closed slice is nowhere dense, giving the condition of Baire used on p. 485.

## Earlier positive results

The Functor Foundation's [version at 3b3f0b5](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/FormalConjectures/ScottishBook/45.lean) includes a separability hypothesis in its main formulation. It records the general nonseparable case separately. Its [proofs](https://github.com/Functor-Foundation/scottish-book/tree/3b3f0b51282389a4199d029e2d7769605f7503fe/Funktor/Open/P45) include positive results for two factors and for several other hypotheses. In particular its [three-factor result](https://github.com/Functor-Foundation/scottish-book/blob/3b3f0b51282389a4199d029e2d7769605f7503fe/Funktor/Open/P45/Three.lean) already implies continuity for three factors on the group of Theorem 1. Section 4 gives another argument that only requires the last homomorphism to have abelian image on an open subgroup.

A literature and public GitHub search on 18 December 2026 found no previous complete negative answer in the printed generality. Searches included the problem number, products of homomorphisms, automatic continuity, nonseparability, Baire classes, isotropy, the authors' names and records citing the 1998 article. GitHub checks included issues, pull requests and non-default branch tips. File selection and indexing limit the coverage. These checks do not establish priority.

## Points to check in the argument

1. The notation is for a pointwise product. Each factor separately preserves multiplication. The translations act on functions, and conjugation is by a fixed permutation independent of the input.
2. At the identity every factor is the identity. The constraint that the tested set omit zero is necessary. It makes the addition and evaluation permutations commute, so the four conjugates telescope to the desired commutator.
3. The group is a direct product with a discrete factor. No continuity of the map from the Cantor group into its discrete copy is used. Initial-coordinate cylinders give continuous self-maps on the entire product, including the exceptional slice.
4. For the exponent calculation, squaring first removes the shift. The fourth power is the identity because the two remaining changes interact through the square of the operator $I+S_x$ in characteristic two. The commutators in Section 3 use two distinct nonzero translation parameters.
5. For the positive theorem, the comeagre set is constructed anew for the one sequence being tested. All translations used in the countable intersection stay in its closed separable subgroup. Only convergent products and conjugation by fixed elements enter the limit. No separate convergence of the three homomorphisms is assumed.

## Kernel check

The formal statement is [`Banach45.counterexample`](Banach45.lean). The value of the first coordinate of each formal factor is the identity. The paper retains the input first coordinate in each factor, which also gives identity in the product because that coordinate has exponent two. The Lean witness uses all binary functions and the full discrete permutation group. It does not certify the additional group structure, idempotence, the positive theorem or the historical attribution.

The file was compiled in an isolated directory with Lean 4.35.0-rc2 (compiler commit `11acb17ec6b07a8f9e9173e6845197929540936b`) and prebuilt Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. With this directory followed by the Mathlib and dependency build directories on `LEAN_PATH`, the following checks succeeded.

```sh
lean -o Banach45.olean Banach45.lean
leanchecker --fresh Banach45
leanchecker --verbose Banach45
```

An additional file importing the compiled module printed the same axiom list.

```text
'Banach45.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA-256 of the checked source with LF line endings

```text
6625ff21e72029dab55b2c863f19fba5ae7b4eb4c8e7613181d3c497a46aac7b
```

The kernel check establishes the formal statement relative to its dependencies and standard axioms. Independent review of the mathematical scope and literature is welcome.
