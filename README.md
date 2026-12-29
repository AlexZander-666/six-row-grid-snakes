# Counting longest induced paths by turns in six-row grids

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology

[Paper](paper/article.pdf) · [LaTeX source](paper/article.tex) · [Lean theorems](Lean/SixSnakes.lean) · [Statement definitions](Lean/Contract.lean)

A cell set is counted once, with all side adjacencies present. The endpoints are free. A turn has exactly one horizontal and one vertical neighbor. The coefficient of each width and turn count records sets of maximum size, in fixed coordinates. The series has denominator dividing $(1-x^4y^{10}-x^8y^{12})^2$. The four residue classes have the same exponential rate per column. Only widths congruent to 0 or 1 modulo 4 have an extra linear factor in the leading term.

The maximum area is known. The paper gives precise attributions for the area, earlier fixed counts and transfer methods. The formal development includes its own area proof.

## Reproduce the finite computations

From the repository root, using Python 3.12 with assertions enabled, run

```sh
cd certificate
sha256sum -c PROOF.sha256
python3 -IB verify.py
python3 -IB replay.py
python3 -IB text_audit.py
cd ..
```

The last command checks the accompanying Chinese mathematical note against the tables. In the segment data, T0 through T3 are the exits denoted by E with a subscript in the article.

## Rebuild the proofs

Use Lean 4.33.1. In a fresh clone, populate the dependencies pinned in Lean/lake-manifest.json and their Mathlib cache. The original modules must start without a build directory.

```sh
cd Lean
lake exe cache get
cd ..
python3 -IBu verify.py
```

For a prepared read-only dependencies directory, link it at Lean/.lake/packages in a fresh checkout instead of fetching. The script checks Git revisions, compiles each local module serially and calls leanchecker for each one. It assumes the default Lean layout, Unix path separators and Python 3.12. The independent Python enumerator supplies no axioms to Lean.

## Proof map

* Geometry, Machine and GridAudit work with finite subsets of the coordinate grid. They establish the acceptance and turn rules.
* Bits, Sound, Full, Data, Rows, Trim and Refine check the conversion from the geometry to the labelled graph, including rejected inputs.
* The Band modules prove the score bounds, preserve ties, and split off widths 2 and 6. Words, Vector and Count identify the enumeration with a sum over distinct words.
* Sparse, Tables, Check, Transfer and Assembly prove a polynomial identity on every state. The local equality is checked with no truncation in either variable.
* Growth, Specialize and Model derive the exact totals and asymptotic rates. Columns, Connect, Result and Answer return to the original coordinate sets. SixSnakes discharges the simulation premise of the intermediate results. The final theorem is Six.complete.

The segment decomposition is a second explanation in the paper. The Lean proof takes the polynomial route, without using a classification of strongly connected components.

## Attribution and rights

Bowen Zuo provided the ideas, decisions and methods for the AI-assisted work. AI carried out tasks including writing the code. Xiaojuan Luo oversaw the research direction. The original software and Lean files are licensed under Apache-2.0. The authors retain copyright in the article and accompanying mathematical text. The software license does not apply to those texts.

## Evidence

[Build and claims](verification/run.json) · [Compilation](verification/build.log) · [Kernel replay](verification/kernel.log) · [Types and axioms](verification/types.log)

The first compilation process was interrupted at Trim. The record preserves this and the continuation from Trim in the same clean tree. For a new run, use the uninterrupted command above. After the build, run the following from the repository root to check the declarations.

```sh
(cd Lean && LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true ../verification/Audit.lean)
```

Compile the paper twice with pdfLaTeX from the paper directory. Its tables and appendices are contained in the TeX source. SHA256SUMS covers the files distributed in the verification commit, excluding the checksum file itself.
