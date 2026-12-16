"""Check published arithmetic and descriptive statistics using fixed evidence."""

from csv import DictReader
from decimal import Decimal, ROUND_CEILING
from math import log, sqrt
from pathlib import Path
import re
from statistics import median

evidence = Path(__file__).resolve().parent / "evidence"


def count_summaries():
    expected = {
        ("original", 255): (22029, 21087534490009600),
        ("revised", 255): (15044, 17762012160000),
        ("revised", 126): (13591, 8799528960000),
    }
    with (evidence / "dense.tsv").open() as source:
        for row in DictReader(source, delimiter="\t"):
            schedule = row["schedule"]
            beta = int(row["endpoint_exponent"])
            scaled, storage = expected.pop((schedule, beta))
            nodes = int(row["visits"])
            assert 2**scaled < nodes**100 < 2**(scaled + 1)
            assert storage == int(row["bytes"])
            assert storage > (16 if beta == 255 else 8) * 2**40
            print(f"{schedule} {beta}   log2 visits > {Decimal(scaled)/100:.2f}   bytes >= {storage}")
    assert not expected
    grids = 22 * 41985 * 5374569
    endpoint = 231070672693664
    width = 144**18 * (2 * endpoint**2 + 1)
    for modulus in (736165, 14885, 1445, 401, 145, 101, 65, 65):
        cap = 8 * modulus**2 // 3
        width *= (cap + 1) * (modulus * cap + 1)
    assert width > 2**640 and width * grids > 2**682
    print("Interval product > 2^640   weighted by grids > 2^682")
    assert 15 * 241 + (241 * 240) // 2 == 32535 < 86400
    assert 2**120 // 8 == 2**117
    assert (2**4 - 1) * 2**3 == 120 and 2 * 3 == 6
    print("Separation threshold 32535   one bit per label 2^117 bytes   tables 120 and 6")


def timing_summaries():
    lines = (evidence / "gaussian-times.txt").read_text().splitlines()
    runs = [line.split() for line in lines[1:]]
    assert len(runs) == 9
    expected = {1: ("90.06", "2.33", "0.20", "4.46E-15"),
                3: ("284.61", "7.41", "15.39", "1.15E-13"),
                5: ("516.28", "14.17", "1153.21", "2.19E-12")}
    for w, wanted in expected.items():
        rows = [row for row in runs if int(row[1]) == w]
        assert len(rows) == 3 and len({row[0] for row in rows}) == 3
        times = [format(median(Decimal(row[i]) for row in rows), ".2f")
                 for i in (3, 4, 5)]
        discrepancy = format(max(Decimal(row[8]) for row in rows), ".2E")
        assert (*times, discrepancy) == wanted
        print(f"Width {w}   ms", *times, "  largest absolute difference", discrepancy)
        if w == 1:
            assert all(Decimal(r[5]) < min(Decimal(r[3]), Decimal(r[4])) for r in rows)
        if w == 5:
            ratios = [Decimal(r[3]) / Decimal(r[4]) for r in rows]
            lo, hi = (format(f(ratios), ".1f") for f in (min, max))
            assert (lo, hi) == ("35.8", "37.1")
            print("Matched reference/revised range", lo, hi)

    records = {}
    for line in (evidence / "structured-times.txt").read_text().splitlines()[3:]:
        fields = line.split()
        assert fields[-1] == "certified"
        key = fields[0], int(fields[2])
        assert key not in records
        records[key] = Decimal(fields[4]), Decimal(fields[6])
    assert len(records) == 8
    for s in (16, 64, 256, 1024):
        a, b = records["chain", s], records["star", s]
        peak = max(a[1], b[1]).quantize(Decimal("0.01"), rounding=ROUND_CEILING)
        print(f"Dimension {s}   seconds {a[0]:.5f} {b[0]:.5f}   peak MiB <= {peak}")


def figure_values():
    # Check the two leading factors and their relative change in exponent.
    tex = (evidence.parent / "Cost_Comparison.tex").read_text(encoding="utf-8")
    labels = [re.findall(r"\{([^{}]*)\}", line)
              for line in tex.splitlines() if line.startswith(r"\leadingRow{")]
    # Section 1 of Finite_Costs.tex uses the natural-log L term in its first row.
    log_q = 256 * log(2)
    assert [(name, x) for _, name, x, _ in labels] == [
        (name, f"{sqrt(c_squared * log_q * log(log_q)) / log(2):.2f}")
        for name, c_squared in (("Zhang", 12), ("Our bound", 6))
    ]
    assert [x for _, _, x, _ in labels] == ["151.50", "107.13"]
    change = 100 * (1 - float(labels[1][2]) / float(labels[0][2]))
    assert "at 256 bits" in tex and f"{change:.1f}" + r"\%" in tex
    print(f"Figure 1   leading exponents {labels[0][2]} and {labels[1][2]}   decrease {change:.1f}%")


def toy_examples():
    # A fixed 8-by-8 example over F_17. Check the two basis columns and
    # factorization directly, with no rank computation on elliptic inputs.
    values = range(8)
    ones = [1] * 8
    line = list(values)
    assert ones[0] * line[1] - ones[1] * line[0] == 1
    for h in (3, 4):
        assert 2*h >= 5
        blocks = {}
        for d in range(5):
            columns = []
            for y in values:
                col = []
                for x in values:
                    coeff = sum(2**(i+j) for i in range(3) for j in range(3)
                                if (x >> i) & 1 and (y >> j) & 1)
                    assert coeff == x*y
                    col.append((int(d == 0) + int(d == h) * coeff) % 17)
                columns.append(col)
            blocks[d] = columns
        assert blocks[0] == [ones] * 8
        assert blocks[h][1] == line
        assert all(col == [(x*y) % 17 for x in line]
                   for y, col in enumerate(blocks[h]))
        assert all(col == [0] * 8 for d in range(1, 5) if d != h for col in blocks[d])
        assert all(len(set(blocks[h][y])) == 8 for y in (1, 2, 4))
        print(f"F_17, K=4, h={h}   ranks (all, constant, top)   2 1 {int(h==4)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    count_summaries()
    timing_summaries()
    figure_values()
    toy_examples()
