# Incentive-Compatible Allocation, Preemption, and Congestion Games in Heterogeneous GPU Compute Clusters

Ronak Patel, Avon Labs, December 2026

The manuscript is in [main.pdf](main.pdf) with [LaTeX source](main.tex).
Section 7 maps the numbered results to all 65 Lean theorems in namespace GPU.

## Results

- [Allocation](GpuClusterGames/Allocation.lean) derives the integral payment identity, binary admission tariff, tier pivot incentives, cost recovery condition and proportional sharing loss.
- [Preemption](GpuClusterGames/Preemption.lean) gives a mean-rate completion bill, tier equilibrium and a strict buyback window. Positive useful rate is the service guarantee.
- [Congestion](GpuClusterGames/Congestion.lean) proves the finite improvement property, pure equilibrium existence and sharp affine bounds of 5/2 for unweighted bundles and 4/3 for divisible routing. The speed and friction envelopes apply to the specified two-tier family.
- [Synthesis](GpuClusterGames/Synthesis.lean) proves marginal toll alignment for divisible traffic, the migration peak, joint report incentives and the funded coverage condition. The settlement credit is fixed before route choice. Demand, eligibility and the routing set are public.

## Reproduction

Use Lean and Mathlib v4.33.1, Python 3, Tectonic and GNU coreutils.
In the prepared workspace initialize the shell first.

```sh
source env.sh
nice -n 15 lake build --offline
nice -n 15 python3 audit.py
nice -n 15 python3 verify.py
nice -n 15 tectonic main.tex
```

In a fresh copy, put the pinned Lean toolchain and Tectonic on PATH and
populate the Lake dependencies, Mathlib binary cache and Tectonic bundle
before offline reproduction. The workspace-specific shell setup and
dependency caches are excluded from the distribution. No GPU is needed.

The audit scans project Lean sources and writes kernel dependency reports
to lean_check.log. It allows only propext, Classical.choice and Quot.sound.
The separate standard-library checker enumerates finite choices, compares
exact rational formulas, tests witnesses and checks declaration coverage.
Run `sha256sum -c SHA256SUMS.txt` on the original distribution before
rebuilding. PDF metadata can vary between compilations.

The manuscript is licensed under CC BY 4.0. Code and accompanying software
documentation are licensed under MIT. See [LICENSE](LICENSE).
