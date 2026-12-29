#!/usr/bin/env python3
"""Compile and run the standalone Q4 extremal census (crosscheck/census.cpp).

The C++ program enumerates the subgraphs. Its output is kept in census.out:

    python3 run_census.py > census.out
"""

# Standard Library
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE / 'census.cpp'


def main() -> int:
    with tempfile.TemporaryDirectory() as tmpdir:
        exe = Path(tmpdir) / 'q4_census'
        subprocess.run(
            ['c++', '-O2', '-std=c++17', str(SRC), '-o', str(exe)],
            check=True,
        )
        proc = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
        sys.stdout.write(proc.stdout)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
