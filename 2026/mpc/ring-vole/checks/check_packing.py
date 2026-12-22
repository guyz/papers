"""Check rectangular layouts, signed convolution and one shared rounding shift."""
from random import Random

def multiply(x, y):
    n = len(x)
    value = [0] * n
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            degree = i + j
            value[degree % n] += (1 if degree < n else -1) * a * b
    return value

def check(n, d, N, M, rng):
    q = 1 << 53
    wy = min(N, 1 << (d-1).bit_length())
    wx = N // wy
    x = [rng.randrange(M) for _ in range(n)]
    y = [rng.randrange(M) for _ in range(d)]
    alpha = rng.randrange(q)
    seen = {}
    for i in range(0, n, wx):
        for j in range(0, d, wy):
            X, Y = [0] * N, [0] * N
            for a, v in enumerate(x[i:i+wx]):
                X[a] = v
            for b, v in enumerate(y[j:j+wy]):
                Y[wx*b] = (2*q*v+M)//(2*M)
            for k, raw in enumerate(multiply(X, Y)):
                row, col = i + k % wx, j + k // wx
                if row >= n or col >= d:
                    assert raw == 0
                    continue
                assert (row, col) not in seen
                goal = x[row]*y[col]
                assert 2*abs(M*raw-q*goal) <= M*x[row]
                noise, R = rng.randint(-4, 4), rng.randrange(q)
                S = (R+raw+noise) % q
                seen[row, col] = (M*((S+alpha) % q)//q - M*((R+alpha) % q)//q) % M
                assert seen[row, col] == goal % M
    assert len(seen) == n*d

if __name__ == "__main__":
    rng, count = Random(1407), 0
    for N in (2, 4, 8, 16):
        for n in (1, N-1, N, N+1, 2*N+3):
            for d in (1, 2, 3, N-1, N, N+1, 2*N+1):
                for M in (2, 3, 6, 7, 16, 97):
                    check(n, d, N, M, rng)
                    count += 1
    print(f"{count} rectangular packing and conversion tests passed.")
