# Uniform Mayer coefficients and partition function zeros for high-dimensional hard spheres

**janahesse580 · v1.0.0 · 2026-12-27 · Research preprint · Not peer reviewed**

[中文说明](README.zh-CN.md) · [Versioned release](https://github.com/janahesse580-star/hard-sphere-mayer-zeros/releases/tag/v1.0.0) · [Citation](CITATION.cff)

Version DOI [10.5281/zenodo.25689994](https://doi.org/10.5281/zenodo.25689994)

**[Read the paper](paper/gas.pdf)** (17 pages) · [LaTeX](paper/gas.tex) · [Literature comparison](docs/gas-comparison.md)

## Results

Use exclusion distance one and multiply physical activity by the volume of the Euclidean unit ball in dimension $d$. Let $u_d$ be the probability that the sum of two independent uniform points in that ball has norm less than one. For the activity coefficient $b_{m,d}$ of the correspondingly scaled pressure, put $T_{m,d}=m!|b_{m,d}|/m^{m-2}$.

**Theorem 1.1** gives, uniformly for all integers $m\ge 2$ in high dimension,

$$
\left|\log T_{m,d} + \frac{(m-1)(m-2)}{2m}u_d\right|
\le C m (16/27)^{d/2}.
$$

On a cubic torus of side $L>4$ the estimate holds up to $m\le e^{cd}$ for each fixed $c>0$, with constants allowed to depend on $c$. It bounds a logarithmic error. The multiplicative error need not be small when the order is very large.

**Theorem 1.2** yields the same first correction for the logarithm of the Taylor radius and the logarithm of the nearest zero modulus,

$$
-1+u_d/2+O((16/27)^{d/2}).
$$

The lower bound on the radius already follows from [Fernández, Procacci and Scoppola, equations (4)–(11)](https://arxiv.org/abs/0705.1658v1). The main additional estimate here is the lower bound on the surviving tree mass. It supplies the matching upper bound on the radius. The finite-period argument counts possible wraps after conditioning on selected tree steps.

**Theorems 6.1 and 1.3** use a separate matching in configuration space. They bound the volume of separated configurations and relate the number of zeros at exponentially large radii to optimal sphere packing. The estimate near the smallest modulus does not control the far count.

**Proposition A.1** constructs two discrete partition systems with identical limiting activity coefficients and exponentially different capacities. Their agreement with Euclidean hard spheres is limited to the stated asymptotic estimate. Euclidean realizability is not assumed.

## Checks and their scope

| Program | What is checked |
| --- | --- |
| [check_trees.py](code/gas/check_trees.py) | Two tree partitions against an independent coloring count on 33,866 labelled graphs. The priority calculation uses integer order counts for 1,335,239 tree and chord-set pairs. Also checks 348 circle coefficients, strict scale comparisons and the wedge and sibling counts. |
| [check_overlap.py](code/gas/check_overlap.py) | Exact odd-dimensional integrals through dimension 201 against a separate finite sum, then high-precision numerical diagnostics through dimension 100,000. |
| [check_volume.py](code/gas/check_volume.py) | Integer checks of separation and injectivity modulo translation for 6,408 interpolations on small grids. Ties are counted and excluded. |
| [check_models.py](code/gas/check_models.py) | Tree recursion against the Lagrange formula through order 35 in seven cases. Coefficient signs and bounds through order 20 on 46,370 finite partition systems, including repeated layers. |

The optional [Lean directory](lean/README.md) checks the finite weighted inequality behind Lemma 4.1, and lists all five axiom reports in [verification.txt](lean/verification.txt). The step-law reduction, tree estimates, analytic inequalities and main theorems remain mathematical proofs outside Lean. None of the numerical checks establishes an asymptotic claim.

## Reproduce

Use Python 3.12 in a clean virtual environment. The reference logs use CPython 3.12.16. From the top of the extracted release run

```sh
python -m venv .venv
# Activate the environment, for example "source .venv/bin/activate" on Unix
# or ".venv\Scripts\Activate.ps1" in PowerShell.
python -m pip install -r requirements.txt
python verify.py
```

The [manifest](SHA256SUMS.txt) lists the SHA-256 digest of every distributed file except itself. Keep the original bytes, including LF line endings. The verifier checks those digests, runs each script under `code/` with assertions enabled and compares standard output to the corresponding log under `results/`. For a digest check alone use `python verify.py --skip-examples`. On systems with different numerical libraries, inspect any last-digit changes. The optional `--allow-output-differences` prints changes while still requiring every script to succeed. The recorded checks used strict comparison. Finite tests help detect errors and do not prove asymptotic assertions.

For a clean typesetting check install [Tectonic](https://tectonic-typesetting.github.io/) and run

```sh
python verify.py --skip-examples --pdf
```

The build uses Tectonic 0.17.0 (build 20260731). The first run may need Internet access for TeX packages. Each standalone source includes its bibliography. The verifier uses a temporary directory, checks the compilation log and leaves the published PDFs unchanged. PDF metadata and font subsets can differ between builds. The manifest identifies the distributed PDFs.

For the optional Lean 4.37.0 check see the [specific setup](lean/README.md). This experiment is separate from the default verification command.

## Research process and status

janahesse580 set the objectives, directed the research and authorized public release. OpenAI Codex performed substantial mathematical development, proof revision, literature searches, programming, verification and writing. The checks were internal. There has been no external peer review. The literature comparison is limited to the sources examined and makes no priority guarantee. The question whether $-\log_2(\Delta_n)/n$ converges for the optimal density of unrestricted Euclidean sphere packings remains open.

## Reuse

The original paper material, TeX sources, documentation and result logs are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original programs are under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for scope and [CITATION.cff](CITATION.cff) for citation metadata.

## Suggested citation

janahesse580 (2026). *Uniform Mayer coefficients and partition function zeros for high-dimensional hard spheres*. Version 1.0.0. Zenodo. [10.5281/zenodo.25689994](https://doi.org/10.5281/zenodo.25689994).
