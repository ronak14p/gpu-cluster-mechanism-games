# Independent Referee Report (Round 1)

**Manuscript:** Incentive-Compatible Allocation, Preemption, and Congestion Games in Heterogeneous GPU Compute Clusters
**Artifact:** Lean 4.33.1 + Mathlib v4.33.1 formalization (`GpuClusterGames`), `verify.py`, `audit.py`, `main.tex` / `main.pdf`
**Review date:** 2026-12-17

Final Verdict: APPROVE
Blockers: 0

---

## 1. Summary of the submission

The paper studies three mechanisms for a heterogeneous GPU cluster, each formalized in Lean:

1. **Allocation:** single-parameter Myerson characterization with discontinuous monotone service, binary admission tariffs, a tier-level Groves/Clarke pivot with a zero-service outside option, cost-recovery and impossibility conditions, and an envy-freeness/efficiency frontier.
2. **Spot/reserved preemption:** mean-rate completion accounting, a threshold tier equilibrium, a loss barrier, a truthful buyback, a strict gain window and the hazard frontier, and a funded-coverage corollary.
3. **Congestion:** Rosenthal potential and the finite improvement property, PNE existence, atomic $(5/3,1/3)$-smoothness giving PoA $\le 5/2$ with a tight 3-player/6-resource witness, nonatomic $(1,1/4)$-smoothness giving $4/3$ with a tight Pigou witness, closed-form speed/migration-friction envelopes for divisible and two-job traffic, Pigouvian (marginal-cost) toll optimality with an explicit quadratic remainder, and a combined settlement/joint-incentive construction.

## 2. Formal verification audit

| Check | Result |
|---|---|
| `nice -n 15 lake build --offline` | exit 0, "Build completed successfully (3248 jobs)", **0 warnings, 0 errors** |
| Fresh re-elaboration of every module (`lake env lean <file>`, bypassing cached `.olean`s) | all 5 files rc=0, **no output (0 warnings)** |
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `@[extern]`, `implemented_by`) | **0 occurrences** (manual grep of all 5 `.lean` files, plus `audit.py`'s scan) |
| `nice -n 15 python3 audit.py` | `PASS: 65 / 65 theorems, 5 Lean files, standard axioms only` (`propext`, `Classical.choice`, `Quot.sound`) |
| Theorem count | 65 by hand count (Allocation 19, Congestion 21, Preemption 11, Synthesis 14). This matches the abstract, README and `audit.py` |
| Declaration map (Sec. 7) | all 65 `\decl{}` names exist in Lean, every theorem is listed exactly once, and there are no orphans in either direction |
| `sha256sum -c SHA256SUMS.txt` | all 15 entries OK |

Note: `audit.py` regenerates `lean_check.log` by design. That file is not in `SHA256SUMS.txt`, and the checksum verification still passes after the run.

### 2.1 Faithfulness of definitions (adversarial reading)

- **DSIC / IR (`truthful`, `rational`):** these are the standard single-parameter quasi-linear definitions over nonnegative types and reports. `myerson` is a true iff: monotone $q$ on $[0,\infty)$, $t(0)\le 0$, and $t(v)=vq(v)-\int_0^v q+t(0)$. The proof uses a uniform-mesh rent comparison (`meshBound`, `rentBound`) and needs no continuity or differentiability, so the claim that it "permits discontinuous monotone service" is genuinely supported. The integrand is extended by $q(\max(z,0))$, and the manuscript says so.
- **Binary admission (`criticalPrice`, `binaryTariff`):** the result fully characterizes every DSIC+IR tariff for $q=a\mathbf 1_{\{v\ge k\}}$. The degenerate case $a=0$ is handled correctly ($b=0$).
- **VCG / Clarke pivot:** `pivotTruth` is the Groves dominance inequality against the allocation chosen at any misreport, with $H$ independent of the report. `pivotIR` requires a feasible zero-service outcome attaining $H$, which is exactly Clarke's outside-option condition. `dropJob` supplies that outcome for the fractional menu. `tierPivot` proves that a gross-welfare maximizer solves the designated job's Groves objective. $H$ is a parameter with stated hypotheses rather than a formal `sSup`, and the paper says so openly ("The proofs take the maximizing inequalities as inputs").
- **Budget balance:** `costRecovery` is an exact rearrangement. `monopolyDeficit` correctly derives $t(v)\le t(0)\le 0<C_0$ for constant service.
- **Envy-freeness:** `envyBoundary` is envy over physical service before transfers, as the proof text says. `sharingLoss` gives the welfare frontier $a-f(a-b)$ together with its equality case.
- **Preemption model:** `rate`, `spot` and `margin` match Prop. 4.1 and Thm. 4.2 term by term. `viable` encodes exactly the four prose requirements of Thm. 4.4. `gainWindow`, `windowExists` and `hazardFrontier` are exact iffs, not one-directional bounds. The window is non-vacuous: `rebateBoundary` exhibits a viable contract at $b=3$ and a boundary failure at $b=4$.
- **Congestion games:** the definitions of `Nash`, `load` and `bill` use post-deviation loads (`Function.update`), so this is genuine atomic Nash and not a fluid approximation. `exactPotential` is the exact Rosenthal identity. `finiteImprovement` is `WellFounded improves`, which is precisely the finite improvement property. `pureExists` minimizes the potential over the finite product of menus.
- **PoA bounds:** `atomicPoA` ($2D(x)\le 5D(y)$) holds for arbitrary Boolean-bundle menus and affine latencies with nonnegative coefficients. `fluidPoA` ($3D(x)\le 4D(y)$) holds for the Wardrop variational inequality on an arbitrary feasible set $S$, assuming nonnegative equilibrium flow.
- **Sharpness:** `crossNash` + `sharpAtomic` (cost 15 against optimum 6, so $5/2$) and `networkWitness` + `sharpFluid` (Pigou, $4/3$) certify both bounds as tight.
- **Tolls:** `tollGap` keeps the quadratic remainder $\sum_j a_j(y_j-x_j)^2$. `tollOptimal` and `tollRatio` give PoA $=1$ for marginal-cost tolls on any feasible set.
- **Envelopes:** `fluidSplit` (unique equilibrium), `bestSplit` (optimum with a square gap), `fluidEnvelope` (three-branch closed form) and `migrationPeak` (peak $4/3$ exactly on $\rho+2\tau=2$) are each proved as stated. For two jobs, `twoPhases`, `twoBest`, `twoExtrema` and `twoPeak` cover the equilibrium phases, the optimum, the best/worst equilibria, and the equality case $c=1$, $n=2$.

I found **no vacuous hypotheses and no hidden tautologies in any headline result**. A few auxiliary statements carry harmless unused hypotheses (see §5).

## 3. Independent numerical verification

`nice -n 15 python3 verify.py` passes. It reports 16,224 payment comparisons, 960 pivot deviations, 6,552 tier choices, 33,696 funding tests, 5,043 atomic inequalities, 8,281 fluid inequalities, 1,089 speed/friction pairs, 3,125 settlements and 4,096 joint contracts, and confirms the map coverage. The script uses exact `Fraction` arithmetic and imports no Lean output, so it is not a circular self-check.

To guard against shared assumptions, I ran my own in-memory checks, written independently of `verify.py`:

- **Atomic witness, rebuilt from the Lean definitions** (`home j = {(j,F),(j,T)}`, `cross j = {(j+1,T)} ∪ {(k,F): k≠j}`): enumerating all 8 profiles gives exactly the equilibria all-home (cost 6) and all-cross (cost 15). The optimum is 6, so the ratio is $5/2$.
- **3,000 random small atomic affine games** (2–3 players, 2–4 resources, random bundle menus): every pure NE satisfies $2D(\text{NE})\le 5\,\mathrm{OPT}$.
- **Divisible envelope:** maximizing over $c\in(0,4)$ on a 1/200 grid gives the maximum $4/3$ at exactly $c=1$, and grid optima agree with $x_*=\min(c/2,1)$.
- **Two-job model:** brute-force enumeration of both jobs' choices for $c\in[1/2,3)$ reproduces $K_*=\min(c+1/2,2)$, $n_-$, $n_+$, the bound $3K\le 4K_*$, and equality iff $c=1$.
- **Example 6.2:** $e=3/4$, spot bill at $u=1$ equals $3$, $M/p=4$, $b=3$ is viable, and $b=4$ ties reserved service exactly. The hazard-frontier equivalence holds.
- **Example 6.3 table:** divisible case $3/4$, $1$, PoS = PoA = $4/3$; two-job case $3/2$, $2$, PoS $=1$, PoA $=4/3$. All entries are confirmed.
- **Algebraic identities in the proofs:** for $n=1$ the slack is $(m-1)(m-2)$. For $n\ge 2$, $4\cdot\text{slack}=(2m-3n)^2+11n^2-12n$, and the fluid slack is $a(m-2n)^2+bm$. All are verified symbolically by hand.

Every numerical value in `main.tex` agrees with the Lean statements and with `verify.py`.

## 4. Manuscript audit

- **Compilation:** a fresh `tectonic` compile of `main.tex` in an isolated scratch copy produces **0 overfull and 0 underfull boxes** and no undefined references or citations. `pdftotext` output is **byte-identical** to the shipped `main.pdf` text. The PDF has 11 pages and contains no `??`.
- **Theorem-to-Lean map:** I compared each of the 22 rows against the Lean statements and found them accurate, with hypotheses matching (e.g. "nonnegative service" ↔ `hq`, "nonnegative equilibrium flow" ↔ `p`, "positive rate" ↔ `h`). Prose-only material is explicitly scoped in the paragraph after the table: interpreting resources as devices or memory paths, the procurement office, the timing of the fixed routing credit, and dividing two-job costs into displayed ratios.
- **Limitations** (verifiable demand/VRAM, exogenous interruption incidence, the mean-rate model, separability of the joint mechanism, the stylized speed/contention law) are stated candidly in Secs. 2, 5.3 and 8.
- **Bibliography:** all 11 entries were checked for authors, venue and year, and are correct.
- **README / CITATION.cff / LICENSE:** these are consistent with each other (MIT for code, CC BY 4.0 for the manuscript), give accurate reproduction steps, and match the 65-theorem count.

## 5. Hygiene and leak check

I grepped `main.tex`, `main.pdf` (text), all `*.lean`, `*.py`, `README.md`, `CITATION.cff`, `LICENSE`, and this report. They contain **no internal tracker markers, no local home-directory paths, no private-network IP addresses, no host nicknames and no email addresses**. The only `@` occurrences are Lean `@improves`, LaTeX column specifiers, and the `@[extern` pattern inside `audit.py`'s forbidden-token regex.

## 6. Non-blocking suggestions (optional)

1. **State $c\ge 1/2$ explicitly in Thm. 5.6.** Lean (`twoPhases`, `twoExtrema`, `twoPeak`) assumes `1/2 ≤ c`. In the paper this follows from $c=\rho/2+\tau$ with $\rho\ge1,\tau\ge0$, but the theorem re-introduces "slow latency $c$" without the bound. For $c<1/2$ the stated $K_*$ and $n_-$ would be wrong, so making the inherited assumption explicit would help readers. Similarly, Thm. 5.5 inherits $c>0$.
2. **Unused hypotheses.** `migrationPeak` (`_hs : 1 ≤ rho`, `_ht : 0 ≤ tau`) and `sharingLoss` (`_hf`, `_hs`) carry hypotheses their proofs never use. These are harmless, and the statements still hold without them. Dropping them, or adding a remark, would show that the results are slightly more general.
3. **Wording in Thm. 3.4.** "Free of positive transfers" would be clearer as "never pays the job (pivot charge $\ge 0$)", which is what `pivotTransfers` proves. A short remark composing `dropJob` with the observation that deletion leaves $O$ unchanged would also make the fractional-menu rival bound $O(x)\le H$ fully explicit.
4. **Notation collisions.** $q$ denotes both single-parameter service (Sec. 3.1) and the routing charge (Thm. 5.8), and $k$ denotes both the admission threshold and the buyback cutoff. Consider renaming one of each pair.
5. **Attribution.** For the atomic $5/2$ bound, consider also citing Awerbuch, Azar and Epstein (STOC 2005), who obtained it independently of Christodoulou and Koutsoupias.
6. **Depth of individual theorems.** Several theorems are short algebraic rearrangements (e.g. `costRecovery`, `tierEfficiency`, `usefulWork`, `hazardFrontier`, `budgetWitness`). Their inclusion is honest and the map lists them faithfully. A sentence noting which results carry the main technical weight would help readers calibrate the 65-theorem count: the mesh-based Myerson identity, the Rosenthal potential, the two smoothness bounds with their tight witnesses, the toll gap, and the envelopes.

## 7. Conclusion

The formalization is complete, warning-free, and uses only the standard axioms. The definitions are faithful to standard mechanism design and congestion-game theory, and the headline bounds ($5/2$ atomic, $4/3$ nonatomic, toll PoA $=1$, envelope peak $4/3$ on $\rho+2\tau=2$) are proved in Lean and certified tight by explicit witnesses. The manuscript states its results accurately and scopes its institutional interpretations honestly. The independent numerical checks reproduce every value in the paper. I find the submission publication-ready.

Final Verdict: APPROVE
Blockers: 0
