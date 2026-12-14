"""Compare both independent word enumerators after parity cancellation."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify import words
from checks import ordered_words

def main():
    cases = 0
    for d in range(1, 7):
        for h in range(1, 5):
            s = d + 2*h - 2
            for n in (s, s+1):
                original = {w + (0,)*(n-s) for w in words(d, h)}
                alternate = Counter(tuple(0 if row[i] == 'u' else row[i]+1
                                          for i in range(n))
                                    for row in ordered_words(d, h, n))
                reduced = {w for w, m in alternate.items() if m % 2}
                assert original == reduced, (d, h, n)
                if (d, h, n) == (2, 2, 4):
                    print(f"Ordered example: {sum(alternate.values())} occurrences, "
                          f"{len(reduced)} words after cancellation")
                cases += 1
    print(f"Two independent word lists agree in all {cases} comparisons, including padding")

if __name__ == '__main__':
    main()
