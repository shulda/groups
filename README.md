# Ramsey theory of finite groups in Lean

This project formalizes the Ramsey theorem for finite groups equipped with an
arbitrary linear order. Embeddings preserve the group operation and the order.
The theorem is formulated for colourings of embeddings, which are equivalent
to colourings of copies because finite linear orders are rigid.

## Build

```sh
lake exe cache get
lake build
```

Lean and Mathlib are pinned by `lean-toolchain` and `lake-manifest.json`.

## Proof status

`RamseyGroups.FiniteOrderedGroupRamsey` states the target for one linear order.
`RamseyGroups.finiteOrderedGroupRamsey_of_acyclic_alphabets` gives the integrated
reduction with explicit hypotheses.

- The sparse picture construction includes the finite set Ramsey theorem,
  overlap normalization, the Hales–Jewett partite construction with closed
  separations, and elimination of induced squares and pentagons. Its remaining
  input is the existence of finite acyclic alphabet groups at cutoff five.
- The table presentation turns a collision of distinct generators into a
  labelled bigon with an interior vertex of degree between two and five. The
  code checks the oriented edge incidences and face permutation. The remaining
  argument establishes injectivity by operations on planar maps.
- Finite transfer includes the proof of virtual freeness, the coset tree and
  the Hales–Jewett iteration. The remaining geometric argument proves that
  one star step turns the product bound `2L` into the bound `L`.

The finite quotient construction uses Rosendal's subgroup-product separation
argument. It takes bounded integer metric EPPA as a hypothesis.
