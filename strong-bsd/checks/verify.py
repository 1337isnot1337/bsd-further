"""Build the two finite checks and compare their output with every stored row."""

import csv
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def table(name, expected):
    with (HERE / name).open(newline="") as stream:
        rows = list(csv.reader(stream, delimiter="\t"))[1:]
    if len(rows) != expected or len({tuple(row[:3]) for row in rows}) != expected:
        raise ValueError(f"Unexpected or duplicate rows in {name}")
    return rows


def verify(single, mixed):
    # Each single-prime result has one summary and one matrix witness.
    expected = []
    for n, rank, q, h, index, order, columns, shifts, residues in table("finite-tests.tsv", 108):
        r = int(rank)
        vectors = [field.split(",") for field in (columns, shifts, residues)]
        if [len(v) for v in vectors] != [r * r, r, r * r]:
            raise ValueError(f"Invalid witness dimensions at {n}, {q}")
        nonzero = str(int(int(order) > 1))
        expected.append(["integral", n, q, h, "1", "1", nonzero, index, order])
        expected.append(["witness", n, q, *vectors[0], *vectors[1], *vectors[2]])
    actual = [row.split() for row in single.splitlines()
              if row.startswith(("integral ", "witness "))]
    if actual != expected:
        raise ValueError("Single-prime identities or witnesses differ from finite-tests.tsv")

    pairs = [row.split() for row in mixed.splitlines() if row[:1].isdigit()]
    if pairs != table("mixed-tests.tsv", 528):
        raise ValueError("Prime pairs differ from mixed-tests.tsv")
    if any(symbol != det for p, q, modulus, symbol, det in pairs):
        raise ValueError("A mixed symbol differs from the determinant")


def run(name, directory):
    binary = Path(directory) / name
    subprocess.run(["g++", "-std=c++20", "-O2", "-fsanitize=undefined",
                    "-fno-sanitize-recover=all", str(HERE / f"{name}.cc"),
                    "-lflint", "-lgmpxx", "-lgmp", "-o", str(binary)], check=True)
    return subprocess.check_output([binary], text=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        verify(run("moment-check", directory), run("mixed-check", directory))
    print("Matched 108 single-prime witnesses and 528 prime pairs.")
