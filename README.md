# When a bridge hurts more than once

The 11-page paper is in [main.pdf](main.pdf). The LaTeX source is [main.tex](main.tex).
The model uses identical unit travelers, directed routes and aggregate physical delay. Its parameters are a bridge slope and the common constant delay on the outer paths.

## Results

- Theorem 2 describes all pure equilibrium and optimal loads, including ties. The discrete marginal toll implements exactly the optima. Uniform calibration is unique among common nonnegative multiples of that toll.
- Theorem 3 counts disjoint intervals of aggregate harm. For n at least four, all n separate for possible harm exactly above floor(n/2) and for universal harm already at equality.
- Theorem 4 finds the sharp worst equilibrium ratio for each fixed bridge slope. Corollary 6 gives its parity-sensitive uniform envelope and a matching series of parallel stages. The series-parallel assertion covers the specified product family only.

## Rebuild

Run from this directory with Bash, Python 3.10 or later, Lean and Mathlib 4.33.1, Tectonic 0.17.0, Poppler and GNU coreutils. The checked environment used Python 3.14.8 and the cached Tectonic bundle. The local Lake package cache is reused through an untracked symlink. No external cache contents or transient build products are part of the source manifest. On another machine provision the pinned dependencies and the Tectonic bundle before the offline replay.

    sha256sum --check SHA256SUMS.txt
    ./build.sh

The script builds the modules, computes the dependency report again, runs the exact verifier, regenerates both TikZ inputs, compiles the PDF with a fixed epoch, checks page count and scans public text. It compares the outputs with the original manifest without rewriting the manifest. Byte identity is tested on this toolchain. Absolute dates in the PDF metadata come from the fixed epoch.

For the standalone arithmetic and figures run

    python3 verify.py

This only uses the standard library. It checks the archived dependency report against all theorem names and a three-axiom allowlist. Rechecking the proofs requires Lake. The audit can be replayed separately with

    source env.sh
    lake build
    lake env lean Audit.lean | diff -u axioms.txt -

## Coverage

[Network.lean](Network.lean) proves the general finite incidence game results, the equivalence of six route constraints with the balanced band, the harm criterion, strong marginal pricing and the parallel no-harm result.
[Braess.lean](Braess.lean) proves the separation threshold and its extrema, the sharp ratio at fixed bridge slope, the uniform parity bound and explicit attainment, and the parallel stage comparison.
[Audit.lean](Audit.lean) requests dependencies of every theorem in the two modules. The report is [axioms.txt](axioms.txt).

The network formalization takes the displayed post-move inequalities and ordered load feasibility as its definitions. The translation from paths, component counting on the real line, progression inversion and composition of stages are mathematical arguments in the manuscript. The mechanism and inequalities work over rationals in Lean. The paper explains the extension to real parameters. The formal results have no dependence on the finite test grid.

[verify.py](verify.py) computes payoff changes at actual post-move loads before comparing with the band predictions. It exhausts the path populations for each sample. For each population, fixed slope and toll multiplier, the deviations have affine dependence on the outer delay. Breakpoints and test points are exact fractions. Tested slopes include each separation equality for population sizes four through ten. Component counts use the ordered point and open-cell outcomes. Rendering rounds coordinates only. See [verification.txt](verification.txt) for totals.

## Scope of the overlap check

The supplied read-only catalogue contained 84 entries. The 17 supplied research directories in the requested range were checked for matching topics and results. The earlier heterogeneous cluster paper includes affine Rosenthal exactness and a divisible marginal toll. The downstream power paper has a continuous procurement fee. Those are related background. The present contribution concerns discrete bridge loads, repeated harm intervals, the finite parity correction and the fixed-slope extremum. No matching results were identified in that corpus. Neither this search nor the literature discussion certifies worldwide priority.
