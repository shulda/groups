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

`RamseyGroups.FiniteOrderedGroupRamsey` states the target.
`RamseyGroups.finiteOrderedGroupRamsey_of_sparsePictures` proves it from three
explicit hypotheses: sparse Ramsey pictures, planar development of compatible
tables, and finite transfer of marked subgroup families.

The checked development includes coset lift geometry, the reduction to a common
identity, presentations of multiplication tables, and short polygon
retriangulations. It proves the finite profile quotient construction from
bounded integer metric EPPA and a finite-index normal free subgroup, using
Rosendal's subgroup-product separation argument. The transfer modules also
formalize the group maps associated with Hales–Jewett lines.

The remaining proof obligations are the full sparse picture construction,
the planar disk argument for injectivity of table development, and the
Bass–Serre product argument needed to iterate finite family transfer.
