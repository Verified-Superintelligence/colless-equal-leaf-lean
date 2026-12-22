# Equal-leaf collisions for Colless-like tree indices

Devin Liu · Verified Superintelligence, Inc.

[Statement of record](Challenge.lean) · [Proof](Solution.lean) · [Provenance](formalization.yaml) · [Apache 2.0](LICENSE)

## What is proved

A fully symmetric tree has a single branching degree at each internal level. Read these degrees from root to leaves as a word. Each letter gives that many identical copies of the remaining tree, so height is length, leaf count is product, and unequal words give different unordered shapes. A leaf corresponds to the empty word. If every vertex of out-degree d contributes f(d), the size obeys V(aw) = f(a) + a V(w), starting at f(0).

For arbitrary real f and words over {2,3,4}, put A = f(3) − 2f(2) and B = f(4) − 3f(2). The relation below means that aA + bB = 0 for some integers a,b, not both zero. This includes the case of a zero difference.

| Declaration in Colless | Meaning |
|---|---|
| classification | Distinct words of equal product and equal size exist if and only if the relation holds. |
| same_depth | Under the relation there are such words of equal length. |
| collision | Every integer weight has a collision of equal length and product. |
| unsound | For every integer weight and local score vanishing on constant tuples, some tree has score zero without a common level shape. |
| unsound_nat | The soundness obstruction for natural weights, coerced to integers. |

The two real-weight results concern words. They do not characterize soundness across unequal products. For example, f(0) = f(2) = 0, f(3) = 1 and f(4) = √2 separate equal-product words, yet a leaf and a binary cherry both have size zero.

## Proof guide

1. [Counting](Counting.lean). The reciprocal products at depth n sum to (13/12)ⁿ. The possible products have the form 2ⁱ3ʲ with i ≤ 2n and j ≤ n. At a fixed product P the magnitude of an integer size is bounded by a constant times P, since the tree has fewer internal vertices than leaves. Distinct integer sizes would therefore make the reciprocal mass at each product bounded, contradicting exponential growth.
2. [Rigidity](Rigidity.lean). Let Nᵢ count vertices of out-degree i. Then N₂ + 2N₃ + 3N₄ = P − 1. The last internal level contains more vertices than all earlier levels combined, so its degree is identified by the largest count. Its size is P divided by that degree. Remove it and repeat. Thus P, N₃ and N₄ determine the word.
3. [Classification](Solution.lean). The size is P f(0) + (P−1) f(2) + N₃ A + N₄ B. A collision forces an integer relation by subtracting sizes and using rigidity. Conversely, the relation makes (A,B) proportional to (b,−a). Apply the counting theorem to the auxiliary integer weights b at 3 and −a at 4, zero elsewhere.
4. [Trees](Definitions.lean). For integer weights, join the two symmetric trees below a binary root. Every local score vanishes but the branches have different shapes. Children are enumerated by finite indices and each internal node has at least two children. The shape predicate ignores ordering. The Lean score accepts integer sizes and returns a real value. The proof needs only vanishing on constants. Restrict an ordinary dissimilarity to integer inputs for this instance.

## Checking

Use Lean 4.36.0 with the pinned Mathlib release. Dependencies and a compatible Mathlib cache require network access on the first build. On Linux with bubblewrap and user namespaces available, run

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The five deliberate statement placeholders in Challenge are expected. Solution imports the proof files separately. The Comparator configuration permits only propext, Classical.choice and Quot.sound. The release contains no compiled modules.

## History and contributions

[Mir, Rotger and Rosselló (2018)](https://doi.org/10.1371/journal.pone.0203401) introduced the criterion for soundness. Their Lemmas 14–15 and proof of Proposition 16 supply the last-degree recovery argument. [Keita Baba (2026)](https://github.com/kei825/open-questions-2026/tree/d40fc3a3ac538e08e1bc31cf45b5d1204a2c34c8/biology/colless-like-index) previously proved the integer and rational obstruction in Lean and described a three-degree variant. The focus here is the real-weight equivalence at fixed leaf count. This development uses separate proof code.

Devin Liu directed the research at Verified Superintelligence, Inc. Claude developed the initial integer argument. OpenAI Codex located the earlier work, developed the classification, wrote the formalization and documentation, and performed local checks. A separate AI session reviewed the proof and statement alignment. No external peer review is claimed.
