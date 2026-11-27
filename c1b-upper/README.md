# C₁b (Erdős Minimum Overlap) Upper Bound Certificates

Three rational step-function upper bounds for the Erdős minimum overlap constant `C₁b`:

| Certificate | `N` | `D` | Exact Reduced Fraction | Upward-Rounded Bound | SHA-256 |
| --- | ---: | ---: | --- | --- | --- |
| `results/C1b_trackA_18816_record.json` | `18,816` | `2⁴⁰` | `270730612195671389820648367 / 710848381933401954727231488` | `0.3808556354300538179622784` | `1841597176a99e402b6bd80bbdc05ef0813a52e9e7b3bdfd51bcd719e3d94012` |
| `results/C1b_trackB_4704_compact.json` | `4,704` | `10⁸` | `1492954114005062083 / 3920000000000000000` | `0.3808556413278219599489796` | `453e085ae38cc7368687ee46b0cd7dfb99597bf77d5688258d895e822857d226` |
| `results/C1b_trackB_9408_D1e9.json` | `9,408` | `10⁹` | `1791544912799022658531 / 4704000000000000000000` | `0.3808556362242820277489371` | `9cbd861f73ee268be79d6aca995ea6689ddc0bed63b99a98a26388b1cefaf36e` |

All three witnesses strictly beat `[A2026]` (`0.38085855031642856010...`), Grad2026 PR #368 (`0.38085647111543024239...`), and PR #414 (`2462273619527794579322422405079 / 6465103708838880000000000000000 = 0.38085601258978320592...`). In `C1b_trackB_4704_compact.json`, every convolution sum satisfies `T_m ≤ 8,957,724,684,030,372,498 < 2⁶³ - 1`, fitting inside a signed 64-bit integer.

## Reproduction

Run all three completely independent zero-float exact integer verifiers from this directory:

```sh
shasum -a 256 -c SHA256SUMS
python3 verify/verify_kronecker.py --negative-controls results/*.json
cc -O3 verify/verify_ntt_crt.c -o /tmp/verify_ntt_crt && /tmp/verify_ntt_crt results/*.json
cc -O3 verify/verify_bruteforce_i128.c -o /tmp/verify_bruteforce_i128 && /tmp/verify_bruteforce_i128 results/*.json
```
