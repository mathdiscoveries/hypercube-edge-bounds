# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/crosscheck/census.cpp` | It has no description | Sections 4, 7 | not run for this page; used by `crosscheck/run_census.py` |
| `paper/crosscheck/run_census.py` | Compile and run the standalone Q4 extremal census (crosscheck/census.cpp). | Sections 4, 7 | not run for this page |
| `paper/figures/make_figures.py` | Generate crisp 300-DPI body figures for hypercube draft7 in the hughes-article palette. | not named in the text | 2 s |
| `paper/recompute.py` | Run the printed Section 1 Python box verbatim and verify the hypercube draft7 finite certificates, dimension-7 arithmetic, Q_4 totals, 29 Lean triples, and 24 Table 2 pairs. | Sections 1, 4, 7 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 14: External Q_4 extremal census (0 at 19 edges; 8,320 labelled in 30 classes at 20 edges) | by the program, not in Lean | `paper/crosscheck/run_census.py`, not run for this page; no record of its output lies beside it, `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
They need Python 3 and matplotlib.
The programs in C need a C compiler.

## Files that the paper promises

"prior-work search logs"

- `prior-work/search-1.md`: a copy; the account of who did the search, two sections on our own checks of it and the list of our working files are taken out, and names of working sessions are reworded; the record files that it names are not here. SHA-256 of the original: `b739d37d47e32802d0af5f31a5b9be33df9ad02573c00803dfe4859349d2fcaf`; of this copy: `d605f27015f2fc5a4a5e2ffd4ce124490336c7fe65a34a0e9cba0755e11f5a23`.

These files belong to the edition 2026-12-27-v10 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`.
