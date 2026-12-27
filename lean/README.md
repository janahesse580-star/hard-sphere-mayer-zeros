# Local check of the insertion estimate

This small Lean experiment verifies the finite weighted inequality used for adding one two-step exclusion penalty. It is supplementary. None of the papers is fully formalized.

The theorem `Insertion.log_insertion` compares two weighted sums on a finite type. The nonnegative weight $w$ includes the tests disjoint from a new test $A$. The tests $b_j$ for $j\in s$ are its previously inserted neighbours. Write $W=w\prod_j(1-b_j/3)$ and $m$ for summation. Each test lies in the unit interval. Under $w$, the mean of $A$ is $u$. For each $j$, undoing a specified list $t_j$ of factors in $w$ restores mean $u$ for $b_j$. The conclusion is
$$
\log\frac{m(W(1-A/3))}{m(W)}
\ge -u/3-u^2/6-(3/2)^{|s|}u^2\sum_{j\in s}(3/2)^{|t_j|}/6 .
$$
One can take the finite law of the joint Boolean test pattern for any fixed tree. This reduction, the probabilistic mean identities, tree enumeration, integrals and asymptotics are mathematical steps outside the Lean file.

## Recheck

Use Python 3 and Lean 4.37.0. The pinned Mathlib commit is given in lakefile.toml. With elan and Lake available, run from this directory

```sh
lake update
lake exe cache get
python verify.py
```

With the matching Lean executable and compiled dependencies already on `LEAN_PATH`, run `python verify.py --direct` instead. The supplied log uses this latter route. The five declarations use only the standard logical dependencies shown in the log. No code generation shortcut is needed.
