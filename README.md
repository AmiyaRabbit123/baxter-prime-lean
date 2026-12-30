# Stable prime ideals in free commutative Rota-Baxter algebras

PeiFeng Zeng, Hunan University of Technology, Zhuzhou, Hunan, China.
[ORCID 0009-0005-4672-9619](https://orcid.org/0009-0005-4672-9619).

This repository hosts the Lean 4 proof accompanying the preprint. For the
review branch and the mechanical verification results, see the pull requests.
The check runs on the pull request's head commit, not a moving branch.

## What is checked

`Challenge.lean` declares the problem using the one-generator universal
property for commutative unital algebras. It has five intentional `sorry`
placeholders for comparison. `Solution.lean` is independent, with proofs
and no placeholders. Do not import the two modules together.

| `BaxterPrime` theorem | Statement |
| --- | --- |
| `powerset_embedding` | At nonzero weight over any field, inclusion of subsets of the natural numbers is equivalent to inclusion of the corresponding stable prime ideals. |
| `infinite_prime_chain` | There is a strictly increasing sequence of these ideals. |
| `zero_power` | At weight zero, `P(a)^(n+1) = (n+1) P(a P(a)^n)`. |
| `killed_power` | `P(a)^p = 0` when a positive integer `p` vanishes in the field and the weight is zero. |
| `radical_contains_image` | Under the same assumptions every radical ideal contains the image of `P`. |

For each finite set of indices, send the generator to a Laurent polynomial
with an independent coefficient at each chosen negative degree. If two
elements survive different tests then both survive the union of their index
sets, by specializing unwanted coefficients to zero. This is the key step
in `family_prime`. The explicit coefficient test is `witness_mem`.

The existence of a free algebra is not a proof target. The extension to all
ideals of a countable polynomial ring, the characteristic-zero integration
argument, the quotient identification and the general base-ring results are
written arguments only. See Li Guo, [Ascending chain conditions in free
Baxter algebras](https://arxiv.org/abs/math/0404441), Theorems 2.1, 4.2 and
Corollary 4.5, for background.

## Reproduction

With Lean 4.36.0 and the pinned Mathlib revision:

```sh
lake exe cache get
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
```

For the verification configuration see `comparator.json` and
`formalization.yaml`. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. This workflow does not submit a
Palomar registry record.

**Provenance.** Primarily AI-generated with OpenAI GPT-6.3 Astra in Codex.
No part has been checked and understood by a human. A passing mechanical
check is not peer review or an assertion of priority.

The original work here is licensed under [CC BY 4.0](LICENSE).
Lean, Mathlib and the external verification workflow retain their own licenses.
