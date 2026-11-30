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
`RamseyGroups.finiteOrderedGroupRamsey_of_planarDevelopment_and_metricEPPA`
reduces it to planar development and bounded integer metric EPPA.

- The sparse picture construction includes the finite set Ramsey theorem,
  overlap normalization, the Hales–Jewett partite construction with closed
  separations, and elimination of induced squares and pentagons. The requisite
  finite acyclic alphabet groups are constructed for arbitrary cutoffs.
- The table presentation turns a collision of distinct generators into a
  labelled bigon with an interior vertex of degree between two and five.
  The capped dart map is connected, its rotation orbits agree with the
  numbered vertices, and switching a parallel pair gives exactly two
  components. The checked link replacement keeps the numbered boundary
  and its labels. To finish injectivity, the lens excision and star
  replacement must be carried out on the class of minimal labelled maps.
- Finite transfer follows from bounded integer metric EPPA. It includes
  virtual freeness, the Bass–Serre coset tree, and the proof that a star step
  turns the product bound `2L` into the bound `L`. The finite quotient uses
  Rosendal's subgroup-product separation argument.

The [optional EPPA integration](integration/metric-eppa) supplies the metric
theorem from AllThoseEPPA. Its ordered Ramsey reduction has only the planar
development hypothesis. The default build uses Mathlib alone and takes metric
EPPA as a hypothesis.
