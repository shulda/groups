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

The [EPPA integration](integration/metric-eppa) proves
`RamseyGroups.finiteOrderedGroupRamsey : FiniteOrderedGroupRamsey` with
no remaining hypotheses. Run `./check.sh` in that directory to build
and audit the theorem. Lean CI checks both this build and the default
Mathlib-only build. The declaration
`RamseyGroups.finiteOrderedGroupRamsey_of_metricEPPA` is available in
the default build.

- The sparse picture construction includes the finite set Ramsey theorem,
  overlap normalization, the Hales–Jewett partite construction with closed
  separations, and elimination of induced squares and pentagons. The requisite
  finite acyclic alphabet groups are constructed for arbitrary cutoffs.
- The table presentation turns a collision of distinct generators into a
  labelled bigon with an interior vertex of degree between two and five.
  A cut along parallel edges gives two spherical components. If one
  parallel edge is interior, excising the lens gives a smaller labelled
  bigon, with a new cap when the labels differ. An interior vertex of
  degree two forces a parallel pair with equal labels. A simple interior
  star of degree three to five is removed and its boundary is filled
  with labelled triangles, giving two fewer faces. This rules out a
  minimal bigon and proves injectivity of the table presentation.
- Finite transfer follows from bounded integer metric EPPA. It includes
  virtual freeness, the Bass–Serre coset tree, and the proof that a star step
  turns the product bound `2L` into the bound `L`. The finite quotient uses
  Rosendal's subgroup-product separation argument.
