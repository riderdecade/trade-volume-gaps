# Contributing

For mathematical review, start with the [statement comparison](docs/fidelity.md) and [proof guide](docs/proof.md). Please give the source page, Lean declaration, and an explicit set of parameters or example when reporting a mismatch. For related work, include a stable link and the precise theorem, especially any restrictions on multiplicity or block size.

For proof changes, preserve the multiset formulation, disjoint supports, fixed block size, exact rank of the incidence tests, and strict interval endpoints. Explain any proposed changes to those definitions. Add a named `#print axioms` check for new public results, update relevant documentation, and run the [verification commands](docs/verification.md). Keep build artifacts, package caches, credentials and local paths out of commits.

Contributions to this repository are distributed under [Apache-2.0](LICENSE).
