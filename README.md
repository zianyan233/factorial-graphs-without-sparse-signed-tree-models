# A Hereditary Factorial Class Without Sparse Signed Tree Models

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25136678.svg)](https://doi.org/10.5281/zenodo.25136678)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · [Paper](paper/main.pdf) · [Source](paper/main.tex)

This preprint answers **Question 6** in Bonnet, Geniet, Kim and Moon, [ICALP 2026, article 40](https://doi.org/10.4230/LIPIcs.ICALP.2026.40), p. 40:7. A hereditary graph class can have at most factorial labelled speed yet fail to admit signed tree models with a linear number of transversal pairs.

## The result

A four-cycle-free graph on `n` vertices and `m` edges needs at least **`m − n` transversal pairs**, even when signs of both kinds are allowed. For the incidence graphs of points and nonvertical lines over the algebraic closure of the binary field:

* The class is hereditary and has at most `2^n (2n²+1)^(2n)` graphs on a fixed set of `n` labels.
* For every power of two `q ≥ 2`, the class contains a graph with `n = 2q²` vertices and `m = q³` edges. Its minimum pair count is between `q³ − 2q²` and `q³ − 2q² + 3q`.
* At `q = 32`, this is **30,720 to 30,816 pairs** for a graph with 32,768 edges. The general lower bound comes from mixed variation, not from searching a sample of trees.

## Verification

The project pins Lean and Mathlib **v4.33.1**. Use a standard Lean toolchain manager with Lake, Bash, the `timeout` command and Python 3.10 or later; the numerical scripts have no nonstandard dependencies. For the first run fetch the pinned dependencies and compiled Mathlib cache, then replay:

```sh
(cd lean && lake exe cache get)
bash verification/replay.sh
```

* [Final theorem](lean/Conclusion.lean) and [support-pair model](lean/Pairs.lean)
* [Proof crosswalk and finite checks](verification/REVIEW.md), [axiom reports](verification/axioms.txt)
* [Citation](CITATION.cff) and [license](LICENSE)

The formal result uses a relaxed hierarchy of node supports, so its obstruction applies to every ordinary full binary tree via the support translation in §2. The constructive upper estimate in §4 is a separate paper argument, not part of the formal theorem. This does not decide the other open questions of the source article.

This is a preprint, not a peer-reviewed publication. AI assistance was used in the arguments, formalization, computation and exposition.
