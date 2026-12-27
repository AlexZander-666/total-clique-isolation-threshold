# The first order with total clique isolation number at least three

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology  
Corresponding author Xiaojuan Luo (luoxj@ecust.edu.cn)

For each integer k ≥ 3, among connected finite simple undirected graphs of order n > k + 2 with total k-clique isolation number at least three, the minimum order is min(3k, 2k + 4) under either of two separate requirements. The graph must stay connected after deleting any one vertex in the first class, or any one edge in the second. A single construction attains both minima for each k.

[Read the paper](output/pdf/threshold.pdf) · [LaTeX](paper/threshold.tex) · [Detailed proof in Chinese](PROOF.md) · [Reproduction notes](REPRODUCE.md)

This treats the first crossing for connectivity two in [Xiao and Zhang, Problem 4.2](https://arxiv.org/abs/2612.41321v1). Sharp upper bounds at every order are outside the claim. The equality classifications there and in [Zhang, Wang and Xu, Theorem 2](https://arxiv.org/abs/2612.37290v1) give context. The proof uses no classification theorem. A pair of adjacent vertices fails as an isolating set precisely when a clique survives outside their closed neighbourhoods. That clique may depend on the edge.

[A prior note, Sections 1–2](https://github.com/Infinilux/xiaoti-kuangzuo/blob/3fb7b83a180a9c3804807e46eb9ae26fb5dadb97/adjacent-math/total-clique-isolation/paper/ConnectivityBounds.md) already gives the bound two through 2k+2 and maximum three at 2k+4 in the bridgeless class. Its [Lean supplement](https://github.com/Infinilux/xiaoti-kuangzuo/blob/1ec93cd9a5fd35437e5e0bd42c62591a2eb8bcd5/adjacent-math/total-clique-isolation/lean/TwoEdgeConnectedSmallOrder.lean) treats the small-order bound. Here the deciding order is 2k+3, attained for triangles and ruled out for k ≥ 4. The constructions attain both minima even under the vertex deletion condition.

## Reproduce the theorem

Use Linux, Bash, Git, Python 3 and Lean 4.33.1 with its leanchecker. Start with a trusted compiled package directory containing the nine Git checkouts in [the lockfile](lean/lake-manifest.json). Each must have .lake/build/lib/lean, including Cli. The script checks their HEADs and reuses their compiled libraries. It does not rebuild third-party dependencies. Set PACKAGES to the absolute path of that directory and run from the repository root.

```sh
sha256sum -c SHA256SUMS
bash scripts/replay.sh "$PACKAGES" recheck
```

Use a fresh output name on each run. This checks three families of graph tests, builds all 11 local modules in order, replays each through the kernel, compares all 119 named declaration types and axiom reports, and checks four altered inputs and their restorations. The trusted axioms are propext, Classical.choice and Quot.sound. There is no external computational certificate.

[Contract43](lean/Contract43.lean) defines admissibility via induced graphs, proves the minimum exists and proves both least-order claims in Isolation43.Literal.pair. [Audit43](lean/Audit43.lean) assigns this proof directly to Isolation43.Canonical. The formal construction proves connectivity after deletion directly. The paper gives a spanning-cycle argument. The bibliography and novelty assessment are outside Lean.

## Credits and terms

Bowen Zuo provided the ideas, decisions and methods and coordinated the work. Xiaojuan Luo supervised the research direction. AI assisted with tasks including writing code. 由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

The original Lean and reproduction code is licensed under [Apache 2.0](LICENSE). The paper, figure and expository text are copyright 2026 Bowen Zuo and Xiaojuan Luo. No additional reuse licence for the paper is granted here. External packages retain their own licences.
