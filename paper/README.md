# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/crosscheck/census.cpp` | It has no description | Sections 4, 7 | used by `crosscheck/run_census.py` |
| `paper/crosscheck/run_census.py` | Compile and run the standalone Q4 extremal census (crosscheck/census.cpp). | Sections 4, 7 | 7 s |
| `paper/figures/make_figures.py` | Generate crisp 300-DPI body figures for hypercube draft7 in the hughes-article palette. | not named in the text | 17 s |
| `paper/recompute.py` | Check the Q_6 witness of Section 1, the 29 certificates for n = 4..32 with Table 2, the Q_7 bound and the saved output of the Q_4 census. | Sections 1, 4, 7 | 1 s |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 14: Q_4 extremal census (0 valid subgraphs at 19 edges, by Lean and by the program; 8,320 labelled in 30 classes at 20 edges, by the program alone) | The full claim relies on a certificate. Partial Lean result: `Hypercube.no_valid_q4_nineteen_edges`. The certificate is needed only for the census at 20 edges. That no valid subgraph of Q_4 has 19 edges is proved in Lean 4, and Challenge.lean states it (no_valid_q4_nineteen_edges); the enumeration finds the same zero again. The C++ program crosscheck/census.cpp enumerates the graphs at 19 and 20 edges; crosscheck/run_census.py compiles and starts it, and crosscheck/census.out is its saved output. recompute.py enumerates nothing at these sizes: it checks that saved output and the sum 15 x 384 + 13 x 192 + 2 x 32 = 8,320. | `paper/crosscheck/run_census.py` (Standalone exhaustive C++17 enumerator and Aut(Q_4) orbit classifier for Proposition 14.)<br>`paper/recompute.py` (Standalone exact integer verifier for Q_4..Q_32 capCertOk evaluations, Table 2 slopes, Q_7 three-radius bound, census.out cross-check, and verbatim Section 1 witness box.) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.15.
The Python import scan found matplotlib.
The programs in C need a C compiler.

## Files that the paper promises

Files named in the paper or its accompanying notes:

- `prior-work/search-1.md`: a copy; the account of who did the search, two sections on our own checks of it and the list of our working files are taken out, and names of working sessions are reworded; the record files that it names are not here. SHA-256 of the original: `b739d37d47e32802d0af5f31a5b9be33df9ad02573c00803dfe4859349d2fcaf`; of this copy: `d605f27015f2fc5a4a5e2ffd4ce124490336c7fe65a34a0e9cba0755e11f5a23`.

Programs supplied with changes:

- `recompute.py`: a copy; the Python box of Section 1 and the rows of Table 2 are written into this copy word for word, because the source of the paper is not in this folder, and it reads StrongerBounds.lean and SmallCertificates.lean from the folder Hypercube of this repository, so start it in a copy of the whole repository. SHA-256 of the original: `b3a291daf80395c2c352c054935f2dcb6cb553f65f8006cd3592930e07bd9df1`; of this copy: `f442db6ba3021a27736e62fc439c25c8e3cfaa23e5f6f2f510f6c9f65e9bef6e`.
- `crosscheck/run_census.py`: a copy; its description also says which file keeps the output; the code is the same. SHA-256 of the original: `3cc08fcd33496bbc9eb33defa1b635109946b9594da6052bcbe165c79d5415a7`; of this copy: `beef8f9e5bf61272f698b2fcaa936c6111f5dcb7bb06339af3591cfa17d4206a`.

These files belong to the edition 2026-12-27-v10 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`.
