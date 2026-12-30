# Verifying Masked Softmax Attention with One Weighted Lookup

**Guy Zyskind** · University of Miami

[Hexagon 2612.11670v1](https://hexagonmath.org/abs/2612.11670v1) · [Paper](main.pdf) · [LaTeX](main.tex) · [Lean](checks/Attention.lean) · [CPU and Metal implementation](checks/) · [Raw measurements](checks/results/) · [AI disclosure policy](../../../AGENTS.md#statement-on-ai-use)

A client knows the signed 8-bit queries, keys and values of one attention head. The server returns integer numerators and denominators whose ratios approximate mathematical softmax on those inputs. The certified absolute error is below 0.0022 in integer value units for the parameters in the paper. This does not certify quantization, model weights, recurrent layers or a complete inference request.

A random output projection supplies the weights in [Soukhanov’s Logup*](https://opencryptology.org/2025/946). The proof uses [Papini and Haböck’s fractional-sum tree](https://opencryptology.org/2023/1284). The address layout keeps a key in one column throughout an interval of visibility. The verifier can thus add or remove its weighted contribution once per endpoint. For a causal head, a separate check against the first key makes the remaining [rectangular packing](https://api.drum.lib.umd.edu/server/api/core/bitstreams/812c7176-4616-4fb5-9059-4037e70d0513/content) fit exactly half the square domain.

The prover sends the integer claims and histogram, receives a 16-byte challenge, then sends a tree proof. Other challenges use Fiat–Shamir in the classical random-oracle model. The inputs and outputs are public. There is no zero-knowledge or model-privacy guarantee.

## Rounded outputs

A client that only needs the normalized answer can accept a rounded code for each coordinate. The prover sends one sum of squared errors per row. A short sumcheck reduces these claims to a single residual evaluation. Its final point also supplies the weights of the existing lookup. The exact denominator is still checked. The certified absolute error of the rational output is at most 0.0021 per coordinate on the same public input domain. This alternative leaves the precise rounding choice and the exact intermediate numerators unspecified.

| Format on ten additional 16,384-token segments | Server MB | Client bytes | Prover including answer | CPU verification |
|---|---:|---:|---:|---:|
| Exact integers | 18.48 | 16 | 161.11 ms | 17.70 ms |
| Rounded codes | 10.60 | 16 | 166.35 ms | 14.30 ms |

[The paired comparison](checks/results/rounded/validation/summary.json) uses five warm trials per method on each of ten disjoint WikiText-2 segments, alternating the order of methods. Traffic fell by 40.6–43.3% across segments. At a modeled 1 Gbit/s, serial transmission plus measured compute time has medians of 329 and 267 ms. We did not time a network. Both methods used parallel encoding, a GPU cutoff of 1,024 summands and the same Metal configuration. This comparison ran separately from the original layout benchmarks below. System load varied between experiments.

[The numerical audit](checks/results/rounded/validation/audit.txt) found a maximum error below 0.000132 in integer value units. [The original inputs](checks/results/rounded/public/audit.txt) and [five edge cases](checks/results/rounded/edges.txt) were also checked. The CPU and GPU transcripts matched under identical live coins. These checks are separate from the security argument.

## Measuring the exact protocol

The following times are medians in milliseconds on one shared Apple M5 Max. Both GPU configurations use CPU code for encoding, projections, the transcript and small reductions. Proof generation includes forming the answer and waiting for GPU work. Values exclude file input, public setup, initialization and network transport.

| Inputs | Trials | Square GPU | Packed GPU | Packed verification on CPU | Server sends |
|---|---:|---:|---:|---:|---:|
| [Six 2,048-token heads](checks/results/final/heads.json) | 42 | 30.08 | 24.05 | 7.53 | 2.71 MB |
| [16,384-token prefix](checks/results/final/scaling.json) | 5 | 452.93 | 317.45 | 78.15 | 18.29 MB |
| [Same prefix, lower crossover](checks/results/confirmation.txt) | 21 | 435.99 | 302.58 | 63.86 | 18.29 MB |

At 16,384 tokens, packing reduces allocated Metal buffers from 10.35 to 5.51 GB. The packed protocol sends 31,840 more bytes than the square control and its terminal verifier does more work. The proof itself is 12,976 bytes. In the repeat experiment the exact integer answer kernel without the proof took 50.52 ms. The measurements establish a saving in prover work relative to the square control. They do not establish a speed record across inference systems.

## Reproduction

Run the following from [checks](checks/) on an Apple Silicon Mac with Metal and the Xcode command-line tools. The build uses Homebrew GMP and OpenSSL 3, Accelerate and runtime Metal compilation. The two Python tests here use only the standard library. The second test needs the binaries built in the preceding step.

```sh
cd checks
python3 intervals.py
bash build.sh build
python3 smoke.py build
```

[intervals.py](checks/intervals.py) compares a sweep with enumerated masks. It covers the interval theorem and the specific windows described in the paper. The Metal prover implements the causal case. [smoke.py](checks/smoke.py) checks CPU and GPU transcript equality with the same challenge, including a wide-gap case. It invokes an independent integer and GMP audit. A rejected altered proof and a passing audit are tests of the implementation. The soundness argument is in the paper.

To regenerate public inputs, use Python 3.12 with PyTorch 2.16.0, NumPy 2.5.5, Transformers 5.27.1, PyArrow 26.0.1, safetensors and huggingface_hub. The first command downloads the pinned Qwen3.5-0.8B model and WikiText-2 test split to the local Hugging Face cache. The second extracts the six heads and four nested prefixes. It checks the SHA-256 digests of the quantized inputs against the archived [heads](checks/heads.json) and [prefixes](checks/long/inputs.json). Different numerical environments may produce different activations. The inputs are not redistributed in this repository.

```sh
python3 get_inputs.py
python3 extract.py
python3 bench.py build measurements
python3 confirm.py build measurements/repeat
```

For only the scaling inputs, use `python3 extract.py --long-only` and `python3 bench.py build measurements --scale`. The original six-head measurements read text fixtures that included an unused header from a preceding experiment. The released loader uses the same Q, K and V bytes in a compact binary file. Loading occurs before timing. Run `python3 gpu.py` with MLX 0.33.0 and NumPy 2.6.0 for the separate [unproved attention controls](checks/results/final/direct.txt).

[bench.py](checks/bench.py) measures the main comparison with a GPU cutoff of 4,096 summands. [confirm.py](checks/confirm.py) uses 1,024 after trying five values on the same data. The additional 21-trial batches are in [results/confirm](checks/results/confirm). System load varied between runs. The paper describes setup, memory use, trial counts and the observed costs of local evaluation.

## Additional measurements of the exact protocol

I used the same Metal kernels and varied the maximum number of threadgroups in the GPU reduction. With 128 threads per group and a crossover at 1,024 summands, the [packed prover](checks/results/crosscheck.txt) took 278.48 ms at 1,024 groups and 273.23 ms at 4,096 groups. These are medians of 20 trials per setting on the long input. The difference is small compared with the variation between runs.

The [layout comparison](checks/results/paired.txt) used 4,096 groups for both layouts. Six pairs of five warm trials alternated which layout ran first. At 16,384 tokens the packed median was 287.88 ms versus 435.00 ms for the square, a 33.8% reduction. The packed verifier took 39.90 ms versus 35.64 ms for the square. In the same run, the packed GPU answer alone took 54.01 ms. CPU verification was faster than local integer evaluation here and slower in the paper’s runs. System load affects that comparison.

An optional [parallel implementation](checks/parallel_rows.hpp) assigns each output row its own byte range. In a separate [30-trial comparison](checks/results/codecs.txt) at 1,024 groups, median preparation time fell from 21.05 to 15.04 ms and CPU verification from 38.10 to 33.54 ms. Total prover time rose from 305.08 to 313.54 ms. The original layout comparison uses the serial row implementation.

With 30 consecutive warm trials in a single process at the same setting, the [serial run](checks/results/sustained-serial.txt) gave 283.76 ms to prove and 35.77 ms to verify. The [parallel run](checks/results/sustained-parallel.txt) gave 288.81 and 37.42 ms. The parallel run came first. The overlapping timing ranges and changing load give little reason to switch defaults.

To repeat the alternating experiments after regenerating the scaling inputs and building the default binaries, run the following from the checks directory.

```sh
python3 crosscheck.py build/packed14 measurements/crosscheck
python3 paired.py build measurements/paired
PARALLEL_ROWS=1 bash build.sh parallel
python3 smoke.py parallel
python3 compare_codecs.py build parallel measurements/codecs
```

The [row tests](checks/row_test.cpp) and [audit log](checks/results/rows-audit.txt) compare the serial and parallel byte streams and the outputs of both parsers, including altered and truncated inputs. A modified string can still encode a valid row. The full verifier independently checks the statement encoded by each row.

To compare the rounded and exact protocols, build with the parallel exact row encoder. Use the pinned inputs above. The first comparison uses six short heads and the four nested scaling prefixes. The second uses ten additional disjoint segments at layer three. The segments may contain text previously seen by a short head. They are disjoint from the original long segment.

```sh
PARALLEL_ROWS=1 bash build.sh parallel
python3 rounded_edges.py parallel
python3 rounded_bench.py parallel measurements/original
python3 extract.py --segments measurements/segments
cmp measurements/segments/heads.json results/rounded/validation/segments.json
python3 rounded_bench.py parallel measurements/long measurements/segments
```

[The rounded reduction](checks/residual.hpp) is enabled by `ROUNDED_OUTPUT` in the `rounded11` through `rounded14` binaries. All use the same GPU shader as the exact version. [The benchmark](checks/rounded_bench.py) checks input digests and packet lengths. Each separate audit runs CPU and GPU proof generation with a common challenge, verifies rejection of altered transcripts and compares the returned coordinates against a blocked binary64 reference.

## Formal coverage

With Lean 4.36.0 and the pinned Mathlib revision, run `lake update` then `lake build` from [checks](checks/). The [Lean log](checks/results/rounded/lean.log) lists 18 checked declarations and their axioms. Appendix A states the hypotheses and the remaining written arguments. The checked statements cover algebraic identities, the causal bijection, the shared residual projection and selected integer and real error bounds. They do not establish the full protocol, the random-oracle bound or the implementation.

The manuscript is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Use `tectonic main.tex` from the paper directory to build the PDF.
