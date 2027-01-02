# Weak BSD reduction notes

This project targets `WeierstrassCurve.Affine.Rat.weakBSD`. For every elliptic curve over the rationals the order of vanishing at one must equal the rank of the rational points. The original challenge, theorem name and three permitted axioms are unchanged.

The baseline is the part of OpenAI Math result 386 reachable from the solution at https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771/lean

The first local commit contains that source unchanged. The pinned environment uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

## Measurements

| Source revision | Modules | Lines | Bytes | Lines removed |
| --- | ---: | ---: | ---: | ---: |
| Upstream subset, 8ba50cc | 14,694 | 2,088,968 | 80,121,115 | 0 |
| Main, ea30cbe | 14,574 | 2,058,399 | 78,859,531 | 30,569 (1.46%) |
| Shared prime densities, 0fc8dbb6 | 14,453 | 2,031,323 | 77,758,490 | 57,645 (2.76%) |
| Shared pricing formula, 5b50e122 | 14,359 | 2,017,245 | 77,203,280 | 71,723 (3.43%) |
| With source notices, d6e72c44 | 14,359 | 2,018,374 | 77,284,568 | 70,594 (3.38%) |
| Shared analytic and tensor arguments, 74611cf8 | 14,301 | 1,996,886 | 76,447,978 | 92,082 (4.41%) |
| Unused helper lemmas, 9e449597 | 14,301 | 1,995,490 | 76,388,662 | 93,478 (4.47%) |
| Unreferenced statements, 4c4eeb91 | 14,301 | 1,993,700 | 76,311,006 | 95,268 (4.56%) |
| Mellin zero bound, e0ddb669 | 14,301 | 1,993,639 | 76,309,049 | 95,329 (4.56%) |
| Unused lemmas by import graph, 871e428e | 14,301 | 1,991,349 | 76,219,286 | 97,619 (4.67%) |
| Rectangular entropy estimate, d8a2f6e8 | 14,297 | 1,990,316 | 76,180,880 | 98,652 (4.72%) |
| Shared logarithmic derivative, eb00bf2d | 14,297 | 1,990,291 | 76,179,816 | 98,677 (4.72%) |
| Generator comparisons, fffc969b | 14,296 | 1,990,015 | 76,168,993 | 98,953 (4.74%) |
| Direct lattice approximation, c436bbb0 | 14,274 | 1,983,143 | 75,905,262 | 105,825 (5.07%) |
| Real transference, 34315106 | 14,274 | 1,982,946 | 75,895,701 | 106,022 (5.08%) |
| Translation invariance from scores, 9c1f4ba6 | 14,243 | 1,978,152 | 75,707,191 | 110,816 (5.30%) |
| Common coefficient bound, d8d514cc | 14,243 | 1,978,121 | 75,705,817 | 110,847 (5.31%) |
| Induction from a line, 12c50e92 | 14,243 | 1,978,122 | 75,706,038 | 110,846 (5.31%) |
| Single-price volume law, 0b6d7c98 | 14,241 | 1,977,825 | 75,693,673 | 111,143 (5.32%) |
| Direct construction of a line, 068b9e98 | 14,164 | 1,952,629 | 74,734,793 | 136,339 (6.53%) |
| Octahedral representation, 3b87f2bc | 14,164 | 1,952,589 | 74,733,440 | 136,379 (6.53%) |
| Tensor rate hypotheses, 1f7c769a | 14,155 | 1,950,464 | 74,645,322 | 138,504 (6.63%) |
| Unused modularity lemmas, 4f214fd2 | 14,155 | 1,949,531 | 74,611,621 | 139,437 (6.67%) |
| Finite place labels, a1a9cb17 | 14,155 | 1,949,497 | 74,610,164 | 139,471 (6.68%) |
| Direct metric comparison, c3da1929 | 14,155 | 1,949,342 | 74,602,838 | 139,626 (6.68%) |
| Joint convexity, 3dbded56 | 14,155 | 1,949,310 | 74,601,370 | 139,658 (6.69%) |
| Tensor product induction, 5420c15f | 14,154 | 1,949,227 | 74,599,084 | 139,741 (6.69%) |
| Gaussian shifts, 2ead76fb | 14,153 | 1,949,140 | 74,595,832 | 139,828 (6.69%) |
| Tensor widths from label prices, e055d68f | 14,117 | 1,943,886 | 74,385,860 | 145,082 (6.95%) |
| Cartesian Gaussian density, 13544990 | 14,105 | 1,942,423 | 74,334,154 | 146,545 (7.02%) |
| Direct sums of tensor prices, e6a0022e | 14,097 | 1,941,348 | 74,292,723 | 147,620 (7.07%) |
| Direct submodularity, 5ca675c0 | 14,094 | 1,941,163 | 74,285,645 | 147,805 (7.08%) |
| Finite height inequality, f7892cbf | 14,082 | 1,939,110 | 74,201,713 | 149,858 (7.17%) |
| Fixed coordinates, 99a584db | 14,071 | 1,934,204 | 74,013,868 | 154,764 (7.41%) |
| Analytic limits, 1c530da1 | 14,071 | 1,934,049 | 74,006,336 | 154,919 (7.42%) |
| Pullback of scores, e4f1318b | 14,071 | 1,933,988 | 74,002,329 | 154,980 (7.42%) |
| One common tensor factor, 15d82da8 | 14,071 | 1,933,705 | 73,987,454 | 155,263 (7.43%) |
| Minimal prime set by aggie7375, 6f393623 | 14,071 | 1,933,701 | 73,987,618 | 155,267 (7.43%) |
| Single Behrend error by aggie7375, f97a18ca | 14,071 | 1,933,700 | 73,987,590 | 155,268 (7.43%) |
| Three primes in one interval, 168f424a | 14,071 | 1,933,655 | 73,986,643 | 155,313 (7.43%) |
| Unused C14 lemmas, 2c103ffb | 14,071 | 1,933,442 | 73,976,825 | 155,526 (7.45%) |
| Scalar extension, 30439d19 | 14,071 | 1,933,412 | 73,975,545 | 155,556 (7.45%) |
| Zeta from the trivial character, 560dea43 | 14,069 | 1,933,130 | 73,965,630 | 155,838 (7.46%) |
| Principal minors by EpsilonPhoenix, f100a96c | 14,068 | 1,932,842 | 73,954,881 | 156,126 (7.47%) |
| One Gaussian tower by aggie7375, 5ad815f8 | 14,061 | 1,931,800 | 73,915,890 | 157,168 (7.52%) |
| Summing a relation by EpsilonPhoenix, 71c56ad3 | 14,061 | 1,931,797 | 73,915,839 | 157,171 (7.52%) |
| Tuple counting by EpsilonPhoenix, 5f687926 | 14,061 | 1,931,792 | 73,915,937 | 157,176 (7.52%) |
| Right-hand slopes by EpsilonPhoenix, b97a6544 | 14,061 | 1,931,789 | 73,915,830 | 157,179 (7.52%) |
| Modular forms by aggie7375, 2233a2ec | 14,053 | 1,930,632 | 73,868,081 | 158,336 (7.58%) |
| Hemisphere projections, shared moments and finite permutations, 90bf3a18 | 14,051 | 1,929,937 | 73,836,563 | 159,031 (7.61%) |
| Direct imports by EpsilonPhoenix, 93005994 | 14,048 | 1,929,880 | 73,834,776 | 159,088 (7.62%) |
| Graph witnesses by EpsilonPhoenix, 68c17134 | 14,047 | 1,929,835 | 73,833,537 | 159,133 (7.62%) |
| Direct tape price by EpsilonPhoenix, 5a4582c4 | 14,029 | 1,927,227 | 73,732,358 | 161,741 (7.74%) |
| Extension from generators by EpsilonPhoenix, e3ecf0aa | 14,029 | 1,927,196 | 73,731,083 | 161,772 (7.74%) |
| Shared balance bounds by EpsilonPhoenix, 803a3b98 | 14,029 | 1,927,146 | 73,731,181 | 161,822 (7.75%) |
| Parallelograms, Laurent series and bucket permutations, d0f412b8 | 14,029 | 1,926,206 | 73,692,157 | 162,762 (7.79%) |
| Direct public imports, 132dcc3e | 14,018 | 1,926,192 | 73,692,665 | 162,776 (7.79%) |
| GHZ heights from the split identity, 06b7a334 | 14,016 | 1,925,912 | 73,682,598 | 163,056 (7.81%) |
| Mellin transforms in weights one and two, 0d2989c2 | 14,016 | 1,925,837 | 73,680,086 | 163,131 (7.81%) |
| Unused window and price lemmas by EpsilonPhoenix, 1eb2d0ad | 14,016 | 1,925,594 | 73,670,713 | 163,374 (7.82%) |
| Bose integrals at q = 0 by EpsilonPhoenix, 70a78b29 | 14,000 | 1,924,026 | 73,613,349 | 164,942 (7.90%) |
| Diminishing increments from submodularity, adcfdfb2 | 13,998 | 1,923,765 | 73,601,830 | 165,203 (7.91%) |
| Fixed-field compactness and unused estimates, 371cb8cd | 13,996 | 1,923,023 | 73,570,078 | 165,945 (7.94%) |
| Shared Hadamard product and quote valuation, 6aa5bbb1 | 13,995 | 1,922,733 | 73,558,497 | 166,004 (7.95%) |
| MapAPI reduction by EpsilonPhoenix, integrated at c6fae7ea | 13,991 | 1,921,786 | 73,515,882 | 167,182 (8.00%) |
| Restore the representation lemma used by Shadow, f8929401 | 13,991 | 1,921,795 | 73,516,320 | 167,173 (8.00%) |
| Tensor prices, places and analytic proofs, 7c8c78dd | 13,982 | 1,917,054 | 73,328,833 | 171,914 (8.23%) |
| Further unused lemmas by EpsilonPhoenix, integrated at e37b244d | 13,982 | 1,916,837 | 73,319,781 | 172,131 (8.24%) |
| Restore the affine distance import, 570d0bc8 | 13,982 | 1,916,838 | 73,319,836 | 172,130 (8.24%) |
| Finite tap envelope and replay fixes by AntDX316, 63df57a0 | 13,980 | 1,916,468 | 73,306,723 | 172,500 (8.26%) |
| Wire price over the rationals by EpsilonPhoenix, 60ce680e | 13,980 | 1,916,371 | 73,303,614 | 172,597 (8.26%) |
| Hecke–Weil interfaces, grid interpolation and arithmetic, b76a93a9 | 13,963 | 1,911,838 | 73,120,759 | 177,130 (8.48%) |
| Interleaving finite states and sparse grids, 93482c82 | 13,962 | 1,911,273 | 73,095,137 | 177,695 (8.51%) |
| Tensor, matching and interval simplifications, 8a4ef91d | 13,962 | 1,909,755 | 73,037,831 | 179,213 (8.58%) |
| Rotation, clock and ramp estimates, b2b1beca | 13,961 | 1,909,418 | 73,024,511 | 179,550 (8.60%) |
| Price increments and quarter bound, bdc77f2f | 13,961 | 1,909,341 | 73,021,371 | 179,627 (8.60%) |
| Shared thermal formula, 855345a3 | 13,946 | 1,906,410 | 72,901,957 | 182,558 (8.74%) |
| Forecast and cyclotomic lift, b2d11e1b | 13,945 | 1,906,349 | 72,899,773 | 182,619 (8.74%) |
| Direct sector bounds and PRs #52–53 | 13,937 | 1,904,326 | 72,811,358 | 184,642 (8.84%) |
| Radial Bose density, d4f25ce4 | 13,934 | 1,903,682 | 72,788,693 | 185,286 (8.87%) |
| Region and pencil laws, local matrices and Cat.Stack | 13,934 | 1,902,805 | 72,748,909 | 186,163 (8.91%) |
| Gaussian mixture and pruning in PR #56 | 13,928 | 1,902,319 | 72,730,485 | 186,649 (8.93%) |
| Nonvanishing from the collision bound | 13,905 | 1,900,625 | 72,668,557 | 188,343 (9.02%) |
| Two tower sections and fewer height laws | 13,902 | 1,899,895 | 72,638,037 | 189,073 (9.05%) |
| Direct calls in modularity and restriction proofs | 13,896 | 1,899,151 | 72,608,923 | 189,817 (9.09%) |
| Uniform kernel bound and shorter assembly | 13,884 | 1,897,121 | 72,527,394 | 191,847 (9.18%) |
| Direct degrees, Hecke actions and Gibbs sums | 13,881 | 1,896,247 | 72,493,658 | 192,721 (9.23%) |
| Direct lane construction, splitting and rank tests | 13,869 | 1,895,221 | 72,457,846 | 193,747 (9.27%) |
| Integral boxes, pencil kernels and Wick expansion | 13,848 | 1,892,382 | 72,351,887 | 196,586 (9.41%) |
| Volumes, ranks and positive dimensions | 13,830 | 1,889,901 | 72,259,800 | 199,067 (9.53%) |
| Rank routes and local factorization | 13,829 | 1,889,192 | 72,246,989 | 199,776 (9.56%) |
| Weight raising, capacity and binary matching | 13,826 | 1,888,134 | 72,205,629 | 200,834 (9.61%) |
| Real Gram rank and determinant cancellation | 13,826 | 1,887,944 | 72,201,714 | 201,024 (9.62%) |
| Witt laws and interval scores | 13,826 | 1,887,691 | 72,191,438 | 201,277 (9.64%) |
| Direct extension, fee and spectator lemmas | 13,819 | 1,887,441 | 72,181,754 | 201,527 (9.65%) |
| One optimizer for both pad estimates | 13,818 | 1,887,395 | 72,180,045 | 201,573 (9.65%) |
| Matrix masks and the least affordable width | 13,818 | 1,887,354 | 72,179,251 | 201,614 (9.65%) |
| Graph scaling, sublattice degrees and profile slots | 13,818 | 1,887,246 | 72,176,200 | 201,722 (9.66%) |
| Pencils, cohomology, scores and energy | 13,813 | 1,886,871 | 72,161,258 | 202,097 (9.67%) |
| Diagonal covariance and quotient restrictions, ff9e4834 | 13,813 | 1,886,836 | 72,160,099 | 202,132 (9.68%) |
| Cone separation, block matrices and transport, aa9500a9 | 13,812 | 1,886,458 | 72,145,485 | 202,510 (9.69%) |
| Direct emitter proofs and tensor links, 8a7e5554 | 13,805 | 1,885,780 | 72,119,984 | 203,188 (9.73%) |
| TeranUpchurch on C03.Lit, ef6210bf | 13,805 | 1,885,575 | 72,111,316 | 203,393 (9.74%) |
| Repair the remaining shadowing call, 921a8fd7 | 13,805 | 1,885,575 | 72,111,332 | 203,393 (9.74%) |
| Main, 6a68c721 | 13,753 | 1,845,329 | 70,551,750 | 243,639 (11.66%) |
| Main, f2d793bd | 13,753 | 1,845,206 | 70,549,044 | 243,762 (11.67%) |
| Main, 6268d0a2 | 13,753 | 1,845,034 | 70,546,247 | 243,934 (11.68%) |
| Main, 86da715c | 13,753 | 1,844,910 | 70,541,925 | 244,058 (11.68%) |
| Main, 4c809987 | 13,749 | 1,844,771 | 70,537,197 | 244,197 (11.69%) |
| Main, 814c1991 | 13,665 | 1,833,218 | 70,090,514 | 255,750 (12.24%) |
| Main, a36f996f | 13,665 | 1,841,595 | 70,476,514 | 247,373 (11.84%) |
| Main, e27e5966 | 13,655 | 1,840,633 | 70,437,356 | 248,335 (11.89%) |
| Main, c909b5ac | 13,655 | 1,840,253 | 70,423,457 | 248,715 (11.91%) |
| Main, 07a25252 | 13,637 | 1,838,874 | 70,372,978 | 250,094 (11.97%) |
| Main, 13f62c1d | 13,624 | 1,835,198 | 70,247,534 | 253,770 (12.15%) |
| Main, d95e2251 | 13,622 | 1,834,848 | 70,235,927 | 254,120 (12.16%) |
| Main, c8416ebc | 13,622 | 1,830,036 | 70,157,896 | 258,932 (12.40%) |
| Main, e1bf8726 | 13,612 | 1,829,504 | 70,139,305 | 259,464 (12.42%) |
| Main, 4822fda0 | 13,607 | 1,829,118 | 70,125,281 | 259,850 (12.44%) |
| Main, 836adda1 | 13,601 | 1,828,568 | 70,102,113 | 260,400 (12.47%) |
| Main, a0f09a75 | 13,588 | 1,826,317 | 70,016,641 | 262,651 (12.57%) |
| Main, 16cb8d0d | 13,576 | 1,825,358 | 69,981,003 | 263,610 (12.62%) |
| Main, 41e2ab6e | 13,561 | 1,822,726 | 69,881,866 | 266,242 (12.75%) |
| Main, 263544bf | 13,562 | 1,822,791 | 69,888,128 | 266,177 (12.74%) |
| Main, baa03de3 | 13,523 | 1,816,110 | 69,722,871 | 272,858 (13.06%) |
| Main, 63bbc8a9 | 13,522 | 1,816,008 | 69,718,500 | 272,960 (13.07%) |
| Main, d26d5f85 | 13,522 | 1,815,548 | 69,698,968 | 273,420 (13.09%) |
| Main, 6cc70ba7 | 13,522 | 1,813,554 | 69,618,239 | 275,414 (13.18%) |
| Main, 77d51c67 | 13,520 | 1,812,461 | 69,578,192 | 276,507 (13.24%) |
| Main, eabe5e6e | 13,493 | 1,809,965 | 69,498,949 | 279,003 (13.36%) |
| Main, e3d4f830 | 13,462 | 1,806,826 | 69,401,653 | 282,142 (13.51%) |
| Main, 1541ead8 | 13,406 | 1,801,963 | 69,229,432 | 287,005 (13.74%) |
| Main, ed1c6ebc | 13,339 | 1,776,925 | 68,374,721 | 312,043 (14.94%) |
| Main, 7093d27c | 13,336 | 1,776,053 | 68,350,411 | 312,915 (14.98%) |
| Main, 95266c96 | 13,331 | 1,769,413 | 68,126,125 | 319,555 (15.30%) |
| Main, 24488374 | 13,294 | 1,756,447 | 67,664,317 | 332,521 (15.92%) |
| Main, 6d8b2c80 | 13,285 | 1,754,958 | 67,610,468 | 334,010 (15.99%) |
| Main, c0c20290 | 13,285 | 1,754,923 | 67,609,953 | 334,045 (15.99%) |
| Main, f99e24a0 | 13,285 | 1,754,894 | 67,609,050 | 334,074 (15.99%) |
| Main, 9366ae5b | 13,285 | 1,754,857 | 67,608,368 | 334,111 (15.99%) |
| Main, e0017652 | 13,285 | 1,753,983 | 67,580,730 | 334,985 (16.04%) |
| Main, a7215d7a | 13,285 | 1,752,867 | 67,540,234 | 336,101 (16.09%) |
| Main, 9035eb10 | 13,285 | 1,752,137 | 67,518,505 | 336,831 (16.12%) |
| Main, 042aec8f | 13,269 | 1,749,148 | 67,425,591 | 339,820 (16.27%) |
| Main, 58b8ae11 | 13,268 | 1,748,795 | 67,424,081 | 340,173 (16.28%) |
| Main, 61058e6c | 13,269 | 1,748,316 | 67,412,373 | 340,652 (16.31%) |
| Main, dd1313ad | 13,270 | 1,747,136 | 67,390,616 | 341,832 (16.36%) |
| Main, 98c0a18d | 13,270 | 1,746,842 | 67,391,433 | 342,126 (16.38%) |
| Main, 57e257b6 | 13,268 | 1,746,642 | 67,385,894 | 342,326 (16.39%) |
| Main, 1d0f6083 | 13,267 | 1,746,241 | 67,379,767 | 342,727 (16.41%) |
| Main, 162ed0be | 13,270 | 1,747,000 | 67,422,585 | 341,968 (16.37%) |
| Main, 5355648a | 13,278 | 1,750,837 | 67,610,269 | 338,131 (16.19%) |
| Main, fc847aa1 | 13,278 | 1,750,434 | 67,603,340 | 338,534 (16.21%) |
| Main, b5ad6e47 | 13,278 | 1,750,120 | 67,598,692 | 338,848 (16.22%) |
| Main, 1b85127e | 13,278 | 1,750,111 | 67,598,304 | 338,857 (16.22%) |
| Main, 179b33f2 | 13,278 | 1,750,099 | 67,597,754 | 338,869 (16.22%) |
| Main, 947ae859 | 13,278 | 1,749,670 | 67,592,313 | 339,298 (16.24%) |

These are cumulative physical source counts, including blank lines and comments. Lake's import parser follows each local module once, starting at the comparator solution. Mathlib, tests, the separate challenge and build tools are excluded. The counts measure source length. They give no estimate of kernel term size or build time.

## Credits for individual improvements

Between [814c1991](https://github.com/1337isnot1337/bsd-further/commit/814c1991eb3c98cd75f0dce2cfbd8e0ee84b62e4) and [a36f996f](https://github.com/1337isnot1337/bsd-further/commit/a36f996fe25217134325c785534329869bf78707), [Jack McCarthy (Deicyde)](https://github.com/1337isnot1337/bsd-further/pull/224) reformatted 6,376 files. Of the 8,377 extra lines, 3,933 carry source notices and 4,444 come from layout changes.

trentmeta removed the unused [quotient gap lemma](https://github.com/1337isnot1337/bsd-further/pull/237) and the private [upper bound in MoneyLse](https://github.com/1337isnot1337/bsd-further/pull/240). These two changes account for 23 fewer lines.

After the formatting change, OpenAI Codex and Cinna Davis [counted mesh cells by their endpoints](https://github.com/1337isnot1337/bsd-further/pull/243), [used the ticket determined by the curve](https://github.com/1337isnot1337/bsd-further/pull/244) and [shared one short model between the rank bounds](https://github.com/1337isnot1337/bsd-further/pull/245). For the upper bound they used [a finite average](https://github.com/1337isnot1337/bsd-further/pull/254). They also [counted sparse matrices by their nonzero entries](https://github.com/1337isnot1337/bsd-further/pull/248), [treated both projections of a disjoint union together](https://github.com/1337isnot1337/bsd-further/pull/250) and [replaced minimax with a weighted cost](https://github.com/1337isnot1337/bsd-further/pull/251). The local polynomial comparison now excludes just the [prime divisors of the discriminant](https://github.com/1337isnot1337/bsd-further/pull/253).

trentmeta removed [an unused image lemma](https://github.com/1337isnot1337/bsd-further/pull/246) and [two unused group definitions](https://github.com/1337isnot1337/bsd-further/pull/247). The [direct import and formatting change in MoneyLse](https://github.com/1337isnot1337/bsd-further/pull/252) added three lines. The [line and flat checks](https://github.com/1337isnot1337/bsd-further/pull/249) use the current proof and remain outside the source count.

Mack Ianni (mack-dot) [used order and positivity directly in the proof about flats](https://github.com/1337isnot1337/bsd-further/pull/259) and [reduced shear elimination to a lattice calculation](https://github.com/1337isnot1337/bsd-further/pull/262). trentmeta [removed two unused lemmas](https://github.com/1337isnot1337/bsd-further/pull/260).

OpenAI Codex and Cinna Davis [continued the logarithmic derivative using the full prime-power ramp](https://github.com/1337isnot1337/bsd-further/pull/258), [simplified the width and variation bounds](https://github.com/1337isnot1337/bsd-further/pull/261), [used one supremum argument for doubling and secant estimates](https://github.com/1337isnot1337/bsd-further/pull/263) and [put the two distinguished indices first in the matrix completion proof](https://github.com/1337isnot1337/bsd-further/pull/266).

Mack Ianni (mack-dot) [simplified the maximum principle and residue averages](https://github.com/1337isnot1337/bsd-further/pull/265), [used one infimum argument for pencil expansion and joint injectivity](https://github.com/1337isnot1337/bsd-further/pull/267) and [derived the left strike slope from secant bounds](https://github.com/1337isnot1337/bsd-further/pull/268). He also [applied the seminorm triangle inequality directly](https://github.com/1337isnot1337/bsd-further/pull/270), [used one error bound for all chips](https://github.com/1337isnot1337/bsd-further/pull/271), [located slice rates from strict halfspace cuts](https://github.com/1337isnot1337/bsd-further/pull/273) and [simplified the choice of shears and steps](https://github.com/1337isnot1337/bsd-further/pull/275).

OpenAI Codex and Cinna Davis [passed clipped kernel estimates to the limit](https://github.com/1337isnot1337/bsd-further/pull/269), [bounded logarithms by natural numbers](https://github.com/1337isnot1337/bsd-further/pull/272) and [used the slot bounds directly](https://github.com/1337isnot1337/bsd-further/pull/276). They [removed unused consequences of the slope, packet and pencil laws](https://github.com/1337isnot1337/bsd-further/pull/277), [bounded the kernel defect by doubling common lower bounds](https://github.com/1337isnot1337/bsd-further/pull/278) and [eliminated the modularity assumption in the shear argument](https://github.com/1337isnot1337/bsd-further/pull/279).

OpenAI Codex and Cinna Davis also [paired opposite signs for both moment estimates](https://github.com/1337isnot1337/bsd-further/pull/281), [derived idempotence from the orthogonal resolution of the identity](https://github.com/1337isnot1337/bsd-further/pull/282) and [used one perturbation witness for the frame estimates](https://github.com/1337isnot1337/bsd-further/pull/283).

In C10, OpenAI Codex and Cinna Davis [used the room’s limiting law directly and closed the finite batches over a single joint system](https://github.com/1337isnot1337/bsd-further/pull/285).

OpenAI Codex and Cinna Davis [used the endpoint strike and shared a lifting lemma](https://github.com/1337isnot1337/bsd-further/pull/287), [built an antitone chain one step at a time](https://github.com/1337isnot1337/bsd-further/pull/289) and [bounded both grid errors by their sum](https://github.com/1337isnot1337/bsd-further/pull/292). They also [shared the integral comparison for decreasing functions](https://github.com/1337isnot1337/bsd-further/pull/288), [used the whole width allowance at the right endpoint](https://github.com/1337isnot1337/bsd-further/pull/290) and [proved the price approximation by a finite Fourier sum](https://github.com/1337isnot1337/bsd-further/pull/294). In the lower rank proof they [kept only forward compatibility for screens](https://github.com/1337isnot1337/bsd-further/pull/295). In C11 they [kept the intermediate grid estimates inside the proof and simplified the ribbon evaluator](https://github.com/1337isnot1337/bsd-further/pull/297).

[aggie7375](https://github.com/aggie7375) [proved the diagram identities directly](https://github.com/1337isnot1337/bsd-further/pull/291), removing 13 modules and 2,936 lines. Mack Ianni (mack-dot) [extended event charts without Zorn’s lemma](https://github.com/1337isnot1337/bsd-further/pull/293).

Mack Ianni ([mack-dot](https://github.com/mack-dot)) [cancelled an inverse unit in the fork identity](https://github.com/1337isnot1337/bsd-further/pull/296), [proved the chart pushforward formula on measurable sets](https://github.com/1337isnot1337/bsd-further/pull/305) and [located each step function jump at the last occurrence of a value](https://github.com/1337isnot1337/bsd-further/pull/306). Mack also [simplified the hinge and Taylor bounds](https://github.com/1337isnot1337/bsd-further/pull/303) and [used one supremum argument for slope and curvature](https://github.com/1337isnot1337/bsd-further/pull/307).

In the rank arguments, Mack Ianni [simplified descent for ring maps](https://github.com/1337isnot1337/bsd-further/pull/299), [removed the column finiteness assumption](https://github.com/1337isnot1337/bsd-further/pull/309) and [used cosine periodicity in the Frobenius recurrence](https://github.com/1337isnot1337/bsd-further/pull/301). In the circuit proofs, Mack [simplified padding and coordinate calculations](https://github.com/1337isnot1337/bsd-further/pull/300) and [used inverse rotations and Boolean complements](https://github.com/1337isnot1337/bsd-further/pull/308).

OpenAI Codex and Cinna Davis [applied the cover estimates directly in C10](https://github.com/1337isnot1337/bsd-further/pull/304) and [proved carry and borrow bounds together](https://github.com/1337isnot1337/bsd-further/pull/311). They also [reflected the interval to bound both endpoint errors](https://github.com/1337isnot1337/bsd-further/pull/310) and [compared adjacent secants before passing to the limit](https://github.com/1337isnot1337/bsd-further/pull/312).

In [PR #315](https://github.com/1337isnot1337/bsd-further/pull/315), Claude removed unused options, namespace openings and proof steps from 2,978 files. The two commits also credit Claude Fable 5.2. The change removed 5,663 lines and added 851 source notices, saving 4,812 lines overall.

OpenAI Codex and Cinna Davis simplified two constructions. In [PR #317](https://github.com/1337isnot1337/bsd-further/pull/317), the calibration uses the same free box for both charts. In [PR #319](https://github.com/1337isnot1337/bsd-further/pull/319), the orchard and variation proofs use the same threshold estimate. Together these changes removed 11 modules and 531 lines.

OpenAI Codex and Cinna Davis also shared two interval arguments. In [PR #318](https://github.com/1337isnot1337/bsd-further/pull/318), six estimates use a common halving argument. Three of them halve the error bound by bisecting an interval. In [PR #320](https://github.com/1337isnot1337/bsd-further/pull/320), reversing an interval lets the same induction start at either endpoint. These two changes together added one module and removed one line.

OpenAI Codex and Cinna Davis shared several estimates across the proof. A single supremum argument bounds both band products in [PR #322](https://github.com/1337isnot1337/bsd-further/pull/322). In [PR #323](https://github.com/1337isnot1337/bsd-further/pull/323), they used the supremum of a sequence to show that a convex sequence bounded above is nonincreasing and its second differences have no strictly positive uniform lower bound. A common limit theorem for integrals of nonincreasing functions replaces five convergence arguments in [PR #326](https://github.com/1337isnot1337/bsd-further/pull/326).

In [PR #324](https://github.com/1337isnot1337/bsd-further/pull/324), OpenAI Codex and Cinna Davis showed that doubling an interval at least doubles the cost deficit. They also avoided a mesh argument by shifting a rank cutoff. In [PR #325](https://github.com/1337isnot1337/bsd-further/pull/325), they compared two overlapping translates to price a segment. In [PR #327](https://github.com/1337isnot1337/bsd-further/pull/327), they used halving in four estimates, including the bound on a quadratic error.

OpenAI Codex and Cinna Davis removed six modules in [PR #328](https://github.com/1337isnot1337/bsd-further/pull/328) by extending coupled pairs directly across two ultrapowers. In [PR #329](https://github.com/1337isnot1337/bsd-further/pull/329), they chose one return rate for all directions in the independence proof. The integer witnessing each return can still depend on the direction.

OpenAI Codex and Cinna Davis put the incoming diagrams in a common receiving system in [PR #332](https://github.com/1337isnot1337/bsd-further/pull/332). They proved the integral bounds once on the support in [PR #333](https://github.com/1337isnot1337/bsd-further/pull/333) and derived both flow and strip rates from monotone additive maps in [PR #334](https://github.com/1337isnot1337/bsd-further/pull/334).

Claude restored the import that supplies `Energy.gradedEI` to the rank proof in [PR #335](https://github.com/1337isnot1337/bsd-further/pull/335). The commit also credits Claude Fable 5.2. OpenAI Codex and Cinna Davis explained how to check that a caller can see a theorem in [PR #338](https://github.com/1337isnot1337/bsd-further/pull/338).

OpenAI Codex and Cinna Davis used one energy argument for both modes and states in the Pascal determinant in [PR #337](https://github.com/1337isnot1337/bsd-further/pull/337). They applied the packet transport lemmas directly in [PR #339](https://github.com/1337isnot1337/bsd-further/pull/339), keeping the jet law only where prices require it. In [PR #341](https://github.com/1337isnot1337/bsd-further/pull/341), they constructed both plane limits on the same graded objects and recovered the calibration from a fine label.

OpenAI Codex and Cinna Davis proved the coupling estimates on the chosen grid in [PR #343](https://github.com/1337isnot1337/bsd-further/pull/343). They showed that convergence on half-open intervals implies vague convergence even when the limiting measure has atoms in [PR #344](https://github.com/1337isnot1337/bsd-further/pull/344). They combined the interpolation arguments for records, sensors and tokens in [PR #345](https://github.com/1337isnot1337/bsd-further/pull/345).

OpenAI Codex and Cinna Davis derived the kernel partition by pairing each packet with the meet of the others in [PR #346](https://github.com/1337isnot1337/bsd-further/pull/346). They used adjoints to deduce the horizontal block rank bounds from the vertical ones in [PR #347](https://github.com/1337isnot1337/bsd-further/pull/347). They constructed the diagonal system and the lane witnesses directly in [PR #348](https://github.com/1337isnot1337/bsd-further/pull/348).

Teran Upchurch proved the Radix counting estimates directly in [PR #349](https://github.com/1337isnot1337/bsd-further/pull/349). The mask estimate now shows how $e < 3$ gives the bound $e^k \le 4^k$.

OpenAI Codex and Cinna Davis deduced the sector condition from the price bound of a chart in [PR #351](https://github.com/1337isnot1337/bsd-further/pull/351). They applied first variation directly in the coupling proof in [PR #352](https://github.com/1337isnot1337/bsd-further/pull/352) and reused the same price witness for the product of local observations in [PR #353](https://github.com/1337isnot1337/bsd-further/pull/353). In [PR #354](https://github.com/1337isnot1337/bsd-further/pull/354) they used the same exhaustion to estimate volumes and detect scores on the grid.

OpenAI Codex and Cinna Davis restored the argument order of `Typed.tint` in [PR #356](https://github.com/1337isnot1337/bsd-further/pull/356) and used the price and separation estimates directly in [PR #357](https://github.com/1337isnot1337/bsd-further/pull/357). In [PR #359](https://github.com/1337isnot1337/bsd-further/pull/359) they adapted Claude’s suggestion for simplifying independent families. Taking the empty stack in the meet identity shows that each member contains the base.

OpenAI Codex and Cinna Davis built four laws for the same rotor together and used the existing lifts in the renewal proof in [PR #360](https://github.com/1337isnot1337/bsd-further/pull/360). In [PR #361](https://github.com/1337isnot1337/bsd-further/pull/361) they optimized directly over the admissible packet prices. In [PR #362](https://github.com/1337isnot1337/bsd-further/pull/362) they used the convexity of a price sublevel set to extend the Gaussian estimate to the convex hull.

In [PR #364](https://github.com/1337isnot1337/bsd-further/pull/364), Adrián Vázquez reused Darboux subdivision in the swing game. On each subinterval, the error depends on how far two decreasing functions fall. The drops telescope, so the total variation is determined by the endpoints.

Teran Upchurch replaced the automated size estimates in `ShaFiniteness` with explicit inequalities in [PR #358](https://github.com/1337isnot1337/bsd-further/pull/358). For example, bounding the factorial in one term of the exponential series gives the required bound on powers of $P$. OpenAI Codex and Cinna Davis clarified the exponent range in [PR #367](https://github.com/1337isnot1337/bsd-further/pull/367).

OpenAI Codex and Cinna Davis used the same finite cubes for pacing and coupling in [PR #365](https://github.com/1337isnot1337/bsd-further/pull/365). When a generator moves a point out of the cube, its translate lies in the next larger cube. Translation is injective, so the increase in size bounds the number of points that leave.

In [PR #368](https://github.com/1337isnot1337/bsd-further/pull/368), OpenAI Codex and Cinna Davis removed the argument that transfers a marked cover to a subsystem. The wall and ray proofs use detection and lexicographic order directly.

In [PR #336](https://github.com/1337isnot1337/bsd-further/pull/336), Teran Upchurch proved the upper and lower slit bounds in `Lens/Columns` together. Both now use the same count of slabs.

In [PR #369](https://github.com/1337isnot1337/bsd-further/pull/369), OpenAI Codex and Cinna Davis built word actions from one-letter words and splits. Claude had found that nothing used the reindexing field. In [PR #371](https://github.com/1337isnot1337/bsd-further/pull/371) they removed the left tensor actions from the arrow and cut proofs, which only tensor on the right.

Teran Upchurch and aggie7375 replaced the `money` tactic with explicit estimates. In [PR #366](https://github.com/1337isnot1337/bsd-further/pull/366), Teran Upchurch used the bound $e^{-P^{5000}} \le P^{-k}$ for $k \le 10^{40}$ to compare powers of $P$ in `C14.Crash`. The estimates for the shelf ([PR #372](https://github.com/1337isnot1337/bsd-further/pull/372)), gadget ([PR #373](https://github.com/1337isnot1337/bsd-further/pull/373)), beacon ([PR #375](https://github.com/1337isnot1337/bsd-further/pull/375)) and terrain ([PR #394](https://github.com/1337isnot1337/bsd-further/pull/394)) also compare powers of the parameters. [PR #395](https://github.com/1337isnot1337/bsd-further/pull/395) covers the calls in `Detect`, `Escarp` and `NFlag`. In [PR #391](https://github.com/1337isnot1337/bsd-further/pull/391), aggie7375 named the bounds behind the estimates in the C04 search and proved most of them with the shared `lcash` tactic. These proofs are longer than the tactic calls. In [PR #399](https://github.com/1337isnot1337/bsd-further/pull/399), Teran Upchurch replaced the last three calls and deleted the library, which had 19 modules and 4,638 lines.

In [PR #396](https://github.com/1337isnot1337/bsd-further/pull/396), Teran Upchurch removed the `tally_cash` family of tactics. The callers now distribute the sums themselves before they call the ordinary solver. In [PR #401](https://github.com/1337isnot1337/bsd-further/pull/401), one lemma about shifting an axis that a wheel depends on covers every admissible axis length and replaces a second proof for a single length.

Rudy Alvarez (rudygt) simplified proofs in 17 files. In [PR #374](https://github.com/1337isnot1337/bsd-further/pull/374), splitting off the unit chip once is enough to compare the two weight sums in the burst estimate. In [PR #376](https://github.com/1337isnot1337/bsd-further/pull/376), the gap in a band follows from $\log t \le t - 1$. In [PR #377](https://github.com/1337isnot1337/bsd-further/pull/377), cancelling $q - 1$ shows that a matrix of order $(q-1)(q+1)$ over the field with $q$ elements has a nonzero lower left entry. In [PR #392](https://github.com/1337isnot1337/bsd-further/pull/392), the cost bound for divisors uses $n \le e^{\log n}$, which also holds at $n = 0$, so the empty sum is no longer a separate case. The commits also credit Claude Opus 5.5. OpenAI Codex proposed the replacements.

Christopher Chedeau (vjeux) replaced several custom tactics with Mathlib's. Identities between block matrices over the quaternions use a named list of `simp` rules in [PR #378](https://github.com/1337isnot1337/bsd-further/pull/378). Identities between products and powers of nonzero complex numbers use `field_simp` in [PR #380](https://github.com/1337isnot1337/bsd-further/pull/380). The transfer rules in `EllipticRank/Low` are an `aesop` rule set in [PR #384](https://github.com/1337isnot1337/bsd-further/pull/384), and the label checks for marked gates use a `simp` set in [PR #385](https://github.com/1337isnot1337/bsd-further/pull/385).

Christopher Chedeau also combined duplicate definitions. In [PR #382](https://github.com/1337isnot1337/bsd-further/pull/382), two kinds of tensor price share one structure, so their common lemmas are proved once. [PR #387](https://github.com/1337isnot1337/bsd-further/pull/387) uses the existing radial relations between slots in place of a second copy. [PR #388](https://github.com/1337isnot1337/bsd-further/pull/388) keeps one set of lemmas about finite sums and states the product and exchange rules for any commutative monoid.

In [PR #397](https://github.com/1337isnot1337/bsd-further/pull/397), k-irona removed the `buy` tactic from the Dusk proofs. A reusable token is nonnegative, and adding it twice is the same as adding it once. With the rule that cash allowances add along successive bounds, this is all the 13 uses need. In [PR #398](https://github.com/1337isnot1337/bsd-further/pull/398), k-irona removed the `foam` and `defoam` tactics. The balance estimate now uses one lemma for both kinds of charge: dividing by the residue of a charge unit differs negligibly from dividing by the unit.

trentmeta removed unused declarations in [PR #379](https://github.com/1337isnot1337/bsd-further/pull/379), [PR #381](https://github.com/1337isnot1337/bsd-further/pull/381) and [PR #389](https://github.com/1337isnot1337/bsd-further/pull/389). [PR #383](https://github.com/1337isnot1337/bsd-further/pull/383) removes a module that only imported three others, and [PR #386](https://github.com/1337isnot1337/bsd-further/pull/386) removes a second name for `canonicalPP`. The definitions in two other small modules moved to `Lit/Sector` in [PR #390](https://github.com/1337isnot1337/bsd-further/pull/390) and to `BundleDefs` in [PR #393](https://github.com/1337isnot1337/bsd-further/pull/393).

Kyle Reagle (kdreagle) removed 93 unused declarations in [PR #400](https://github.com/1337isnot1337/bsd-further/pull/400). In [PR #402](https://github.com/1337isnot1337/bsd-further/pull/402), nine arguments that had been written out two or three times each have one proof. In [PR #404](https://github.com/1337isnot1337/bsd-further/pull/404), 19 lemmas that the project had proved by hand come from Mathlib. The commits also credit Claude Opus 5.6.

In [PR #403](https://github.com/1337isnot1337/bsd-further/pull/403), Claude put back the `@` before two theorems used in the proof of `Join.CT.ArithmeticAPI`. The comparison with the original proof terms had stopped there after [PR #357](https://github.com/1337isnot1337/bsd-further/pull/357). Claude also made small edits during review to [PR #374](https://github.com/1337isnot1337/bsd-further/pull/374), [PR #376](https://github.com/1337isnot1337/bsd-further/pull/376), [PR #383](https://github.com/1337isnot1337/bsd-further/pull/383), [PR #384](https://github.com/1337isnot1337/bsd-further/pull/384), [PR #390](https://github.com/1337isnot1337/bsd-further/pull/390), [PR #399](https://github.com/1337isnot1337/bsd-further/pull/399) and [PR #400](https://github.com/1337isnot1337/bsd-further/pull/400), such as missing source notices. These commits credit Claude Opus 5.6.

In [PR #406](https://github.com/1337isnot1337/bsd-further/pull/406), k-irona used the cut indicators of a point to test membership in a maximal flat. The joint score proof now handles the events its callers use directly. This avoids closing an arbitrary distributive patch and representing all measurable events by lattice indicators.

In [PR #407](https://github.com/1337isnot1337/bsd-further/pull/407), k-irona removed a lower bound for the ramified contribution that no argument used. The prism still supplies the exact sum formula and the Frobenius data.

In [PR #410](https://github.com/1337isnot1337/bsd-further/pull/410), Kyle Reagle (kdreagle) and Claude Opus 5.6 replaced eight arguments with existing theorems. For example, Cayley–Hamilton gives the determinant trick directly, and the same finite interpolation argument works for fields and for rings in which the relevant differences are units.

In [PR #411](https://github.com/1337isnot1337/bsd-further/pull/411), k-irona observed that both applications of the Casimir identity already have eight mutually disjoint test edges. This removes the extension to families with weaker disjointness. The quadratic identity follows directly from the square formula.

In [PR #408](https://github.com/1337isnot1337/bsd-further/pull/408), Claude Opus 5.6 and Cinna Davis (1337isnot1337) removed unused fields and their proofs, unused assumptions and forwarding lemmas. The cleanup also retired unused tactic and display options. The build caught two modules that use `atomized%` through syntax, so the final change retains that elaborator.

In [PR #412](https://github.com/1337isnot1337/bsd-further/pull/412), Kyle Reagle (kdreagle) and Claude Opus 5.6 shortened thirteen proofs. For example, the supremum of the sum of two sets follows from the addition rule for suprema, and a countable set generates a countable additive subgroup by the integer span theorem.

Teran Upchurch used Sion’s minimax theorem to obtain separating weights in [PR #413](https://github.com/1337isnot1337/bsd-further/pull/413). In [PR #428](https://github.com/1337isnot1337/bsd-further/pull/428), OpenAI Codex and Cinna Davis used Claude Opus 5.6’s observation that the contest needs only a nonnegative average. Applying the minimax lemma to the image of the feasible set avoids the translation and the proof of a uniform positive margin.

In [PR #418](https://github.com/1337isnot1337/bsd-further/pull/418), Teran Upchurch used the product rule for pushed-forward measures and uniqueness of Haar measure to compute the modulus.

In [PR #419](https://github.com/1337isnot1337/bsd-further/pull/419), OpenAI Codex and Cinna Davis, with Claude Opus 5.6, constructed the score law on a maximal flat. If each cut indicator belongs to the flat, integration gives the pairing identity for the flag. This removes an intermediate closed cone.

In [PR #421](https://github.com/1337isnot1337/bsd-further/pull/421), OpenAI Codex and Cinna Davis finished applying Claude’s audit of unused assumptions. For instance, the column-shift construction no longer needs the separate pole and rationality proofs for the free part.

In [PR #422](https://github.com/1337isnot1337/bsd-further/pull/422), OpenAI Codex and Cinna Davis gave Dusk and Market a common evaluation map. The two applications now supply their own height estimates and use the same proof of the algebra laws and kernel criterion.

In [PR #423](https://github.com/1337isnot1337/bsd-further/pull/423), Teran Upchurch characterized the relaxed degree as the greatest attainable limit. A single argument now applies to real and matrix degrees. The real case keeps its uniform bound. In [PR #427](https://github.com/1337isnot1337/bsd-further/pull/427), OpenAI Codex and Cinna Davis named the three obligations in a proof of iterated relaxation so that it also works with the shared structure.

In [PR #425](https://github.com/1337isnot1337/bsd-further/pull/425), Teran Upchurch extended the absolute value by the localization theorem. In [PR #426](https://github.com/1337isnot1337/bsd-further/pull/426), Teran Upchurch obtained integral residues directly from the minimality of the valuation ring.

In [PR #435](https://github.com/1337isnot1337/bsd-further/pull/435), OpenAI Codex and Cinna Davis completed work from earlier Codex and Claude sessions. A telescoping argument bounds the sum of the steps and gives a step at most as large as their mean. The packet interface lost three unused laws. The jet construction now uses the finite meet directly. The neutrality and diagonal comparisons use the metric where needed. The cylinder, slot, column and matrix estimates apply at their evaluation maps.

The batch, comparison, padding, stage and bank proofs in RADCOM now supply their own local arguments. The rank circuits use the place and square bounds directly. Subtracting one diagonal identity from the identity for their sum gives the other one. The two rank arguments share a single packet estimate in `Sharp.gates`. The [build](https://github.com/1337isnot1337/bsd-further/actions/runs/51051726349) checked the full import closure and the weak BSD statement. The Join comparison checked 75 declarations through ShortRank.

Teran Upchurch applied Mathlib’s Noetherian module theorem to spans in [PR #430](https://github.com/1337isnot1337/bsd-further/pull/430). In [PR #440](https://github.com/1337isnot1337/bsd-further/pull/440), OpenAI Codex, Cinna Davis and Claude Opus 5.6 used finite generation of the span to get the instance directly, then chose a maximal member using well-foundedness. Teran also extended derivations by the universal property of Kähler differentials in [PR #437](https://github.com/1337isnot1337/bsd-further/pull/437) and used Mathlib’s circle average in the proof that the Pochhammer product is analytic in [PR #438](https://github.com/1337isnot1337/bsd-further/pull/438).

Teran used the descent laws directly in [PR #431](https://github.com/1337isnot1337/bsd-further/pull/431). In [PR #432](https://github.com/1337isnot1337/bsd-further/pull/432) he replaced the trial interfaces by proofs of the batch and rig laws. In [PR #433](https://github.com/1337isnot1337/bsd-further/pull/433) two chambers determine the mean and force the penalty to vanish. In [PR #434](https://github.com/1337isnot1337/bsd-further/pull/434) the division lemma at the chosen points supplies the factorization for the cover. OpenAI Codex and Cinna Davis integrated these last three changes with the current callers in [PR #439](https://github.com/1337isnot1337/bsd-further/pull/439), [PR #450](https://github.com/1337isnot1337/bsd-further/pull/450) and [PR #451](https://github.com/1337isnot1337/bsd-further/pull/451) respectively.

In [PR #441](https://github.com/1337isnot1337/bsd-further/pull/441), OpenAI Codex and Cinna Davis derived the graph bound from the rectangle data after rebasing. In [PR #442](https://github.com/1337isnot1337/bsd-further/pull/442) they carried the mask estimate through the last archive and cabinet steps so the final proof could use it. With Claude Opus 5.6 they let callers supply the equalities in two dependent factorizations, used instances to compose routes and reduced the sum comparison to `focus_sum` in [PR #446](https://github.com/1337isnot1337/bsd-further/pull/446). In [PR #448](https://github.com/1337isnot1337/bsd-further/pull/448) the same team replaced two implementations of the comparison argument in `trop` and `xtrop` with one proof-producing solver. Their separate check in [PR #453](https://github.com/1337isnot1337/bsd-further/pull/453) requires the Join comparison to cover all 75 declarations.

Teran stated the common pencil condition for the two axis arguments once in [PR #443](https://github.com/1337isnot1337/bsd-further/pull/443), used recurrence on the circle to obtain a colour cover in [PR #444](https://github.com/1337isnot1337/bsd-further/pull/444) and bounded nilpotent depth by induction on the quotient in [PR #445](https://github.com/1337isnot1337/bsd-further/pull/445). The volume and mask proofs in [PR #447](https://github.com/1337isnot1337/bsd-further/pull/447) and the comparison and support proofs in [PR #462](https://github.com/1337isnot1337/bsd-further/pull/462) now supply the C09 and C15 stages directly.

In [PR #449](https://github.com/1337isnot1337/bsd-further/pull/449) trentmeta put the spectral value type next to its mass. OpenAI Codex and Cinna Davis restored the matrix measurability import needed by the quota proof in [PR #474](https://github.com/1337isnot1337/bsd-further/pull/474). In [PR #452](https://github.com/1337isnot1337/bsd-further/pull/452) trentmeta applied the minting lemma directly to the test and liveness estimates. In [PR #475](https://github.com/1337isnot1337/bsd-further/pull/475) OpenAI Codex and Cinna Davis used the existing local chart, inertia and related theorems in XL, removing seven interfaces.

Teran obtained split primes from the discriminant of a primitive element in [PR #454](https://github.com/1337isnot1337/bsd-further/pull/454), used the trace pairing for normal coordinates in [PR #455](https://github.com/1337isnot1337/bsd-further/pull/455) and interpolated bounded functionals from the jet reads in [PR #456](https://github.com/1337isnot1337/bsd-further/pull/456). He evaluated the geometric sum for a root of unity in [PR #457](https://github.com/1337isnot1337/bsd-further/pull/457) and separated the eigenvalues by Lagrange interpolation in [PR #459](https://github.com/1337isnot1337/bsd-further/pull/459). In [PR #464](https://github.com/1337isnot1337/bsd-further/pull/464) he used Cayley–Hamilton to get an eigenvector. In [PR #465](https://github.com/1337isnot1337/bsd-further/pull/465) he contracted a prime ideal to find the constant factor. In [PR #466](https://github.com/1337isnot1337/bsd-further/pull/466) he chose a basis of the span of the separating forms.

Teran used the $L^2$ norm of the positive part to bound a Gaussian tail in [PR #458](https://github.com/1337isnot1337/bsd-further/pull/458). In [PR #460](https://github.com/1337isnot1337/bsd-further/pull/460) disjoint finite sets of coordinates give independence of the noise events. In [PR #461](https://github.com/1337isnot1337/bsd-further/pull/461) he compared vague limits on intervals whose endpoints are not atoms. In [PR #463](https://github.com/1337isnot1337/bsd-further/pull/463) he obtained almost everywhere convergence of the averages by summing $L^2$ norms.

In [PR #467](https://github.com/1337isnot1337/bsd-further/pull/467) Teran completed an integral square by Lagrange’s identity. In [PR #468](https://github.com/1337isnot1337/bsd-further/pull/468) he used the maximal ideal of the valuation ring to identify the finite place of an absolute value. In [PR #469](https://github.com/1337isnot1337/bsd-further/pull/469) he convolved an even bump with itself so that the Fourier transform of the convolution is a square.

Teran Upchurch used the shared minor lemma in [PR #470](https://github.com/1337isnot1337/bsd-further/pull/470) to lift full rank from the residue field of a local ring and to select an invertible matrix in the peak change of basis. In [PR #471](https://github.com/1337isnot1337/bsd-further/pull/471) the uniform collar applies Mathlib’s tube lemma to each of the two closed sets separately, instead of to one combined set. Teran bounded the clipping error of a normal variable in [PR #472](https://github.com/1337isnot1337/bsd-further/pull/472) by rescaling to variance one and bounding the eighth power by the power series of cosh. In [PR #473](https://github.com/1337isnot1337/bsd-further/pull/473) the cube descent halves one coordinate at a time and no longer needs a maximal counterexample.

In [PR #477](https://github.com/1337isnot1337/bsd-further/pull/477) Teran removed an unused entropy bound for desks whose rays are the normals of common walls, together with the ray condition it assumed. In [PR #478](https://github.com/1337isnot1337/bsd-further/pull/478) Teran took roots on the upper half-plane by dividing out the finitely many zeros in a disk and gluing over hyperbolic disks about one point. A Vandermonde argument gives the rigid relation between roots of unity in [PR #479](https://github.com/1337isnot1337/bsd-further/pull/479), where the old proof used Fourier inversion. In [PR #481](https://github.com/1337isnot1337/bsd-further/pull/481) Teran sorted the terms of the Rankin sum into geometric bands and got the divergence from one induction against the harmonic series. In [PR #482](https://github.com/1337isnot1337/bsd-further/pull/482) the pivot over the local ring is the coefficient whose numerator has the fewest factors of $p$, and the quotients are written down directly.

Teran showed in [PR #483](https://github.com/1337isnot1337/bsd-further/pull/483) that the finite sums of elements of an infinite closed group of unit quaternions form a real algebra, so the existing orthogonality argument writes every quaternion as such a sum. [PR #489](https://github.com/1337isnot1337/bsd-further/pull/489) proves the empirical approximation from Hoeffding’s inequality and a union bound. In [PR #490](https://github.com/1337isnot1337/bsd-further/pull/490) Teran used B. H. Neumann’s covering lemma to choose a point that no element of a finite set fixes, and a rank bound for the linear relation between too many elements. [PR #491](https://github.com/1337isnot1337/bsd-further/pull/491) defines the fractional ideal of a divisor as a product of prime powers, so its exponents can be read off. In [PR #492](https://github.com/1337isnot1337/bsd-further/pull/492) Teran localized the trial moment inequalities by approximating the random variable with simple functions and passing to the limit by dominated convergence.

In [PR #495](https://github.com/1337isnot1337/bsd-further/pull/495) Teran compared real coefficients directly in five block matrix identities, and in [PR #496](https://github.com/1337isnot1337/bsd-further/pull/496) proved the width identity for the wheel by eliminating two of its four parameters. [PR #497](https://github.com/1337isnot1337/bsd-further/pull/497) lifts $\mathrm{GL}_2(\mathbb F_3)$ to matrices over the 3-adic integers through an explicit list of 48 matrices over $\mathbb Z[\sqrt{-2}]$. In [PR #498](https://github.com/1337isnot1337/bsd-further/pull/498) Teran checked the required facts about $2 \times 2$ matrices over $\mathbb F_3$ by computation.

Teran assembled the C07 crossing rotation directly from its rail, bench, port, shuttle, motor and support theorems in [PR #485](https://github.com/1337isnot1337/bsd-further/pull/485). [PR #486](https://github.com/1337isnot1337/bsd-further/pull/486) does the same for the C14 returns and ridge comparison, and [PR #487](https://github.com/1337isnot1337/bsd-further/pull/487) for the C14 stage exit. In [PR #493](https://github.com/1337isnot1337/bsd-further/pull/493) Teran applied the frame, mesh, contraction, stamp, radix and color matching theorems directly in the flat construction.

Kyle Reagle and Claude Opus 5.6 shortened sixteen proofs in [PR #480](https://github.com/1337isnot1337/bsd-further/pull/480). For example, three limits now follow directly from a derivative, and a nonzero integer vector is its greatest common divisor times a primitive vector. They also replaced interfaces that had a single proof by the theorems themselves. This covers twelve interfaces for the C02 box, stamp and market laws and the enlargement step in [PR #484](https://github.com/1337isnot1337/bsd-further/pull/484), the C07 laws for phase moves, calibration, bridges, decoding and paired cuts in [PR #488](https://github.com/1337isnot1337/bsd-further/pull/488) and 25 interfaces in C08 and C10 in [PR #494](https://github.com/1337isnot1337/bsd-further/pull/494). It continues with 50 interfaces in and around C11 in [PR #499](https://github.com/1337isnot1337/bsd-further/pull/499), 40 in C04 in [PR #500](https://github.com/1337isnot1337/bsd-further/pull/500), 44 in C03 and C06 in [PR #501](https://github.com/1337isnot1337/bsd-further/pull/501) and 38 in the elliptic curve files and C13 in [PR #502](https://github.com/1337isnot1337/bsd-further/pull/502).

Claude Opus 5.6 and Cinna Davis merged these thirty changes together in [PR #503](https://github.com/1337isnot1337/bsd-further/pull/503). Where [#485](https://github.com/1337isnot1337/bsd-further/pull/485) and [#488](https://github.com/1337isnot1337/bsd-further/pull/488) rewrite the same crossing files, the result keeps the direct proofs and drops the assumptions that [#488](https://github.com/1337isnot1337/bsd-further/pull/488) proves. The `Hue` step in `Anechoic` now uses `fresh_hue`, since [#477](https://github.com/1337isnot1337/bsd-further/pull/477) removed the ray condition it read from `Chamber`. The [build](https://github.com/1337isnot1337/bsd-further/actions/runs/51444976596) checked the full import closure and the weak BSD statement. The Join comparison checked 62 declarations through ShortRank in both modes.

### Pull requests 505–561

Kyle Reagle (kdreagle) and Claude Opus 5.6 replaced 21 interfaces that each had a single proof. The clearance, centering and diagonal arguments in [PR #505](https://github.com/1337isnot1337/bsd-further/pull/505) now use their theorems directly. For example, the centering estimates need only the volume laws. [PR #506](https://github.com/1337isnot1337/bsd-further/pull/506) makes the same change for the chart, energy, matrix, coupling and pack arguments.

In [PR #510](https://github.com/1337isnot1337/bsd-further/pull/510), Kyle Reagle bounded the exponential moment of the rejection time by changing the drift of the walk. In the search budget he kept the positive part of earnings above the error threshold through both averages. In [PR #511](https://github.com/1337isnot1337/bsd-further/pull/511), random frames and the Euclidean mesh share a Hamming concentration bound, and the passage from cubes to flats takes one limit. Kyle Reagle and Claude Opus 5.6 proved additivity of event-chart scores from the cuts of the sum in [PR #512](https://github.com/1337isnot1337/bsd-further/pull/512). Reagle used Grok Build on #510 and for the draft of #512.

trentmeta specialized the modulus for rounding an adelic budget to one copy of each exceptional prime in [PR #513](https://github.com/1337isnot1337/bsd-further/pull/513). In [PR #520](https://github.com/1337isnot1337/bsd-further/pull/520), a rational witness for a real number gives a witness for its powers by raising the same rational to the given power.

In a series of maintenance changes, trentmeta put the packing theorem next to the collision bound it uses in [PR #514](https://github.com/1337isnot1337/bsd-further/pull/514), the grading lemmas next to the proof that grading preserves simplicity in [PR #515](https://github.com/1337isnot1337/bsd-further/pull/515) and the selection of a high block next to the bisection in [PR #516](https://github.com/1337isnot1337/bsd-further/pull/516). The field restriction now sits with the basic price operations in [PR #517](https://github.com/1337isnot1337/bsd-further/pull/517). The statement of `Dye` accompanies its proof in [PR #518](https://github.com/1337isnot1337/bsd-further/pull/518), and the sealing lemma accompanies the inventory theorem in [PR #519](https://github.com/1337isnot1337/bsd-further/pull/519). [PR #521](https://github.com/1337isnot1337/bsd-further/pull/521) puts the two width estimates in the round argument. Kyle Reagle spotted an indentation error there.

Mack Ianni (mack-dot) used the distinct commuting roots `B` and `B^q` for a nonsplit generator to identify `B^(q+1)` with the determinant times the identity in [PR #522](https://github.com/1337isnot1337/bsd-further/pull/522). [PR #523](https://github.com/1337isnot1337/bsd-further/pull/523) reused the Wick contraction recurrence and dropped the equal-weight assumption from the Laurent crossing identity. The determinant proof in [PR #721](https://github.com/1337isnot1337/bsd-further/pull/721) later replaced this argument. [PR #524](https://github.com/1337isnot1337/bsd-further/pull/524) derives segment monotonicity and folding from sorting and the CAT inequalities, removing two fields of `Kit`. In [PR #525](https://github.com/1337isnot1337/bsd-further/pull/525), the product of Kronecker function values at opposite arguments follows by taking a limit in the insertion identity. Two Weierstrass arguments now use the orders of the poles.

Mack Ianni constructed simple flags and finite antipodes directly from ladders in [PR #526](https://github.com/1337isnot1337/bsd-further/pull/526) and proved the width bound by telescoping along each column and averaging in [PR #527](https://github.com/1337isnot1337/bsd-further/pull/527). [PR #528](https://github.com/1337isnot1337/bsd-further/pull/528) bounds the Archimedean series by a telescoping sum and uses Mathlib's Gamma integral for the Mellin factor. In [PR #531](https://github.com/1337isnot1337/bsd-further/pull/531), any view defining the score can supply the marginal cuts, so the price comparison no longer needs separate lemmas for lots and bands.

Kyle Reagle and Claude Opus 5.6 replaced the custom search in `brief` with Lean's `solve_by_elim` in [PR #507](https://github.com/1337isnot1337/bsd-further/pull/507) and gave local hypotheses and registered rules a common search procedure in `legal` in [PR #529](https://github.com/1337isnot1337/bsd-further/pull/529). They also removed 2,811 option settings in [PR #508](https://github.com/1337isnot1337/bsd-further/pull/508) and 1,980 declarations unused by the compiled proof in [PR #530](https://github.com/1337isnot1337/bsd-further/pull/530).

mettavector used [product induction in the Atlas Euler formula](https://github.com/1337isnot1337/bsd-further/pull/533). Each factor away from `p` preserves the coefficient at `p^k` for every right factor. Associativity passes this property to the whole product and removes the need to track which finite sets exclude `p`.

In [PR #535](https://github.com/1337isnot1337/bsd-further/pull/535), mettavector constructed the C15 auxiliary polynomial for every positive integer scale. The construction bounds the absolute values of the coefficients by `exp (2h)`. The application to charge blocks still uses the `exp (8h)` bound. [PR #537](https://github.com/1337isnot1337/bsd-further/pull/537) retains the coordinate degree in the denominator of the multiplier cost through the forcing argument.

Theo7c and Claude Opus 5.6 derived the sum of `log p / p` over a moving logarithmic window from log density in [PR #538](https://github.com/1337isnot1337/bsd-further/pull/538), avoiding a subdivision into short windows. They shared the compactness argument for measurable preimages across the calibration, trial, renewal and energy proofs in [PR #539](https://github.com/1337isnot1337/bsd-further/pull/539). In [PR #540](https://github.com/1337isnot1337/bsd-further/pull/540), telescoping in order handles a whole chain and the children of each interval in a refinement. In [PR #541](https://github.com/1337isnot1337/bsd-further/pull/541), translating one period in logarithmic coordinates leaves only the zero shift in the shell integral.

Theo7c and Claude Opus 5.5 proved the affine pullback bound for divergence by smoothing the field locally in [PR #542](https://github.com/1337isnot1337/bsd-further/pull/542). In [PR #548](https://github.com/1337isnot1337/bsd-further/pull/548), plain and baffled rays share the induction over rows and the sum of their costs. In [PR #550](https://github.com/1337isnot1337/bsd-further/pull/550), the planar Minkowski inequality divides the error in the distance bound by `√2` at each doubling. That gives the cube limit without an extra parameter.

Theo7c and Claude Opus 5.6 extended cuts to accessible events by continuity in [PR #543](https://github.com/1337isnot1337/bsd-further/pull/543). They obtained the open-set bound from the closed-set bound by taking complements in [PR #544](https://github.com/1337isnot1337/bsd-further/pull/544). The tail construction in [PR #545](https://github.com/1337isnot1337/bsd-further/pull/545) uses a measurable left inverse on a nonempty standard Borel space. Both callers take this space to be the real line. In [PR #546](https://github.com/1337isnot1337/bsd-further/pull/546), they proved almost everywhere convergence of block averages for bounded sequences whose inner products have the same integral at distinct sufficiently late indices. This covers the trial averages and the exchangeable sequences used here.

For theta sections, Theo7c and Claude Opus 5.6 used finite dimensionality and separating point evaluations to recover coordinates in [PR #547](https://github.com/1337isnot1337/bsd-further/pull/547). In [PR #549](https://github.com/1337isnot1337/bsd-further/pull/549) they recovered slot multiplicities by counting the signals fixed by each cell indicator.

Mack Ianni made one Frobenius norm estimate cover both unit and variable entry bounds in [PR #551](https://github.com/1337isnot1337/bsd-further/pull/551). The lattice proof gets countability from the integer span of the frame basis, and the packing proof combines the fiber embeddings with Mathlib’s `Function.Embedding.sigmaMap`. Taking adjoints now gives the column-space results from their row-space counterparts in [PR #552](https://github.com/1337isnot1337/bsd-further/pull/552). In [PR #553](https://github.com/1337isnot1337/bsd-further/pull/553), differentiating the sigma doubling identity with the product and pullback rules gives the section property of `Y`. One calculation now handles both ways the chart can meet the pole. Ianni derived the defect limit at infinity from theta inversion and the limit at zero in [PR #554](https://github.com/1337isnot1337/bsd-further/pull/554). The two interval laws share the calculation of the mass of `u < s`. [PR #555](https://github.com/1337isnot1337/bsd-further/pull/555) proves once that negation reverses the signs of a cone while preserving smallness.

Mack Ianni reduced six facts about fractions to the corresponding facts for a common denominator in [PR #557](https://github.com/1337isnot1337/bsd-further/pull/557). The same construction now handles changes of budget, multiplication, powers, scalar multiples, approximation and softening.

Theo7c and Claude Opus 5.6 used monotonicity of the slope transform and the pressure to obtain differentiability almost everywhere in [PR #558](https://github.com/1337isnot1337/bsd-further/pull/558). The optimizer argument needs only a dense set of such points. In [PR #561](https://github.com/1337isnot1337/bsd-further/pull/561), the bound `cosh x ≤ exp (x² / 2)` gave a shift tending to zero with the scale, reducing the thermal midpoint proof to one limit.

Theo7c and Claude Opus 5.5 used the fact that a line which stays below another on a ray has no greater slope in [PR #559](https://github.com/1337isnot1337/bsd-further/pull/559). That replaces three separate contradiction arguments. In [PR #560](https://github.com/1337isnot1337/bsd-further/pull/560), pricing a single probe level by the mass of its region gives the estimate for both slabs and cones.

OpenAI Codex, Cinna Davis and Claude Opus 5.6 combined the remaining changes in [PR #556](https://github.com/1337isnot1337/bsd-further/pull/556). The grading bound makes the addition of the two triangle estimates through a fixed flag explicit. The explanations cover the choice of a high block, preservation of supports under field embeddings and both width estimates in a round. The merged adjoint proof omits the two unused full-rank lemmas removed in [PR #530](https://github.com/1337isnot1337/bsd-further/pull/530). Five modules now import the movement bounds from `QPrice` directly because the intervening file had only an unused private lemma left. The housing and movement changes also include the spacing corrections requested in review. Four regression tests check that `brief` closes its goal without touching a sibling, that a failed search allows a fallback, and that `legal` detects a cycle and skips a rule with an undetermined argument. OpenAI Codex and Cinna Davis also removed an unused finiteness assumption in the fiber count and updated the conditional rewrites in the factorization proof.

### Pull requests 562–600

Mack Ianni [integrated the squared trace over the open unit time band](https://github.com/1337isnot1337/bsd-further/pull/564). The boundary has measure zero, so the integral converges without a continuous cutoff. Ianni also counted the lifts in each fiber of a finite quotient without choosing representatives.

Mack Ianni [reused the pullback of a split and the legality of token lookup](https://github.com/1337isnot1337/bsd-further/pull/569) in the club and optimization proofs. In [PR #570](https://github.com/1337isnot1337/bsd-further/pull/570), adding the two observed signals recovers the mixed sum in the Ruzsa bound. Data processing then gives the inequality without a separate shear argument. A single bound covers the test and the mask because both read only the spectator and the sum.

Mack Ianni [used Mathlib’s ladder lemmas](https://github.com/1337isnot1337/bsd-further/pull/571) to transport exactness through linear equivalences. For injectivity in degree zero he wrote the map as a composite of injective maps. In [PR #572](https://github.com/1337isnot1337/bsd-further/pull/572), all pairs of cells are averaged on one product space of style assignments. Independence gives the law of each pair of distinct coordinates.

In [PR #573](https://github.com/1337isnot1337/bsd-further/pull/573), Mack Ianni deduced the discrete valuation ring structure from prime-power factorization and used Noetherian induction on ideals in the strand argument. Repeated division by branch factors gives a tensor expansion whose remainder vanishes on evaluation. A single exponential formula supplies the estimates for `ρ`.

In [PR #574](https://github.com/1337isnot1337/bsd-further/pull/574), mettavector chose the duration before the frequency. Outside a fixed finite set of primes, the comparison holds simultaneously at every positive integer frequency in the stated range. Bounding the occupied fraction from both sides also lets one error estimate cover the probe and beam costs.

Mack Ianni [computed finite-place absolute values directly from ideal norms](https://github.com/1337isnot1337/bsd-further/pull/577). The fiber count uses containment in the prime ideal, avoiding a conversion through a uniformizer. In [PR #578](https://github.com/1337isnot1337/bsd-further/pull/578), subtracting two quotient Grams cancels their common constraint. The diagonal and cross term now follow from that one identity.

Mack Ianni [proved the center identities directly in complete CAT webs](https://github.com/1337isnot1337/bsd-further/pull/579). All pairs are short, so the drift bound for tensors and the triangle inequality give closure under tensor products and zero drift between centers.

Mack Ianni used [one pointwise Gibbs bound](https://github.com/1337isnot1337/bsd-further/pull/580) for the entropy and coding inequalities. For a shifted Gaussian variable, the squared positive and negative parts sum to its square. Taking expectations gives the second-moment bound. A single argument gives both Lipschitz bounds. [PR #581](https://github.com/1337isnot1337/bsd-further/pull/581) uses one estimate for the mass of a trimmed cell in both the panel and single-cell calculations.

In [PR #582](https://github.com/1337isnot1337/bsd-further/pull/582), Mack Ianni proved once that a finite sequence of moves preserves the properties already established and adds the individual losses. This replaces separate inductions in the collection and tour arguments.

Mack Ianni [proved induction on fitted cuts directly](https://github.com/1337isnot1337/bsd-further/pull/583) by splitting the selected fibers into an intersection and a difference. The covering lemma then follows from induction. [PR #584](https://github.com/1337isnot1337/bsd-further/pull/584) uses one CAT(0) estimate for the discrepancy between the image of a chord and the chord between the images, both for radial contraction and for the flow.

In [PR #585](https://github.com/1337isnot1337/bsd-further/pull/585), Mack Ianni used the Schur complement bound to extend a positive matrix on a subset. Keeping a small positive diagonal in reserve gives the strictly positive case. Choosing that reserve still uses continuity.

Mack Ianni [used Cauchy–Schwarz to prove integrability under a Gaussian tilt](https://github.com/1337isnot1337/bsd-further/pull/586). The proof for a cone splits each coefficient into its positive and negative parts. Both bounds on translated events now follow from a lower bound on the likelihood. OpenAI Codex and Cinna Davis applied the same bound to the exponential rejection estimate from [PR #510](https://github.com/1337isnot1337/bsd-further/pull/510) when resolving the conflict.

In [PR #587](https://github.com/1337isnot1337/bsd-further/pull/587), Mack Ianni used Mathlib’s multiset sum lemmas for `dot` and expressed the pile of a bag through this shared additive map. In [PR #588](https://github.com/1337isnot1337/bsd-further/pull/588), Mack lifted representatives of the reduced quotient once. Expanding one digit at a time gives a polynomial in a nilpotent generator. The existing polynomial sampling lemma then supplies the remaining colors.

Kyle Reagle and Claude Opus 5.6 [removed the rank ultraproduct assumption](https://github.com/1337isnot1337/bsd-further/pull/589) from over 500 files. The definition calls the existence theorem directly. The proof imports the lemmas on families of bounded rank from a separate module to avoid a cycle. OpenAI Codex and Cinna Davis kept the deletion of the unused axis lemma from [PR #530](https://github.com/1337isnot1337/bsd-further/pull/530) and marked the modified upstream files.

In [PR #590](https://github.com/1337isnot1337/bsd-further/pull/590), Mack Ianni passed a uniform bound for adding two tensors to the limit. The existing direct sum theorem then applies even at zero width. A shared binary label gives convergence of the widths for nonempty finite sets of sites. In [PR #591](https://github.com/1337isnot1337/bsd-further/pull/591), Mack used the description of a closed convex hull as an intersection of half-spaces and halved the error tolerance to prove equality with mean width.

Mack Ianni [simplified downward propagation on pencil domains](https://github.com/1337isnot1337/bsd-further/pull/592). Every intermediate width lies above the starting point and hence belongs to the domain. Carrying the implication back to the starting point removes the need for a lower reserve in this direction.

Teran Upchurch [replaced the separate grains solver](https://github.com/1337isnot1337/bsd-further/pull/593) by extending `mcash` to compare terms of sums and to call `lcash` when needed. The scale inequalities now form one theorem. In the larger estimates, `pay` proves the error bounds and linear arithmetic combines them. OpenAI Codex and Cinna Davis adjusted the spacing in the new calls and estimates.

In [PR #594](https://github.com/1337isnot1337/bsd-further/pull/594), Kyle Reagle and Claude Opus 5.6 reused one slope comparison in twelve arguments. A fixed cost in the inequality `n * x ≤ n * y + c` disappears when the inequality holds for every positive integer `n`. The proofs also share the limit lemma for flat cuts, the two-scale convoy estimate and a bound on relative error within a band. OpenAI Codex and Cinna Davis adjusted the spacing in the new formulas.

In [PR #598](https://github.com/1337isnot1337/bsd-further/pull/598), Kyle Reagle and Claude Opus 5.6 proved the estimates for both directions of a ray by choosing the sign of the displacement. A single induction on generators handles the comparison of lengths and the inequalities for their increments. The subobject and quotient slides use one lemma that slices each term in a presentation. The identity arrow gives the equality test for grid maps. OpenAI Codex and Cinna Davis adjusted the spacing in the new estimates and reconciled the branch with the merged ultraproduct changes.

Teran Upchurch [removed the forward pass from the `oom` tactic](https://github.com/1337isnot1337/bsd-further/pull/599). The clause-learning search proves the natural-number inequalities without the extra upper and lower bounds that pass supplied. Upchurch measured a rise in compile time from 28 to 39 seconds for `Diag.Parallel`, the hardest case.

### Pull requests 601–627

Mack Ianni [took the linear span of a point and the cone of translation rays](https://github.com/1337isnot1337/bsd-further/pull/601) in the Bose linearization. Each term in the translated copy changes by the same amount, so the maximum over both copies increases by the positive part of that change. In [PR #602](https://github.com/1337isnot1337/bsd-further/pull/602), an affine substitution relates the two tangent polynomials up to a nonzero constant. This proves that splitting is invariant without a separate case for vanishing `c₄`.

In [PR #603](https://github.com/1337isnot1337/bsd-further/pull/603), Mack Ianni put the split data directly in token-tree nodes. One recursor now gives induction, folding and the one-step view. OpenAI Codex and Cinna Davis kept the earlier fixed-signal count from [PR #549](https://github.com/1337isnot1337/bsd-further/pull/549) and specified subtraction within a single type for the kernel and image comparisons.

Mack Ianni [used uniqueness of cluster points](https://github.com/1337isnot1337/bsd-further/pull/604) to prove weak convergence of finite measures with uniformly bounded mass on a compact metrizable space. For R > 0, clipping a test function to `[−R, R]` changes it by at most `f²/R`, so the second-moment bound controls the error in the first moment. OpenAI Codex and Cinna Davis retained the open-set bound from [PR #544](https://github.com/1337isnot1337/bsd-further/pull/544).

Mack Ianni [added the same matrix to the reference and the cost](https://github.com/1337isnot1337/bsd-further/pull/605) to construct separated tangent frames. Disjoint row spaces preserve the rank difference, and nonnegativity puts each column in the kernels of the cost matrix and the added matrix. OpenAI Codex and Cinna Davis kept the two unused pullback lemmas out of the merge.

In [PR #606](https://github.com/1337isnot1337/bsd-further/pull/606), Mack Ianni estimated how much of the smoothing kernel lies in a large ball. This replaces a dominated convergence argument in the Tauberian proof. In [PR #607](https://github.com/1337isnot1337/bsd-further/pull/607), positivity of the basin rate gives positivity of both scale factors. The palette proofs now apply the Rotor bounds directly. OpenAI Codex and Cinna Davis adjusted the spacing in those estimates.

Mack Ianni [proved that the filter of near-minimizers is Cauchy](https://github.com/1337isnot1337/bsd-further/pull/608) for a function bounded below and satisfying a quadratic chord inequality on a nonempty, complete, geodesically convex subset of a CAT space. Closed sublevel sets put the limit at the minimum. In [PR #609](https://github.com/1337isnot1337/bsd-further/pull/609), Ianni used fold identities for finite meets and carried least upper bounds directly to rank windows.

In [PR #610](https://github.com/1337isnot1337/bsd-further/pull/610), Mack Ianni reflected negative rays to prove the line isometry and reduced the tensor estimate to single entries by induction. In [PR #611](https://github.com/1337isnot1337/bsd-further/pull/611), the union of owner clusters gives the home board of a region that admits a valid cover. For an `o`-small legal family in which each region admits a valid cover, the union of the home boards gives a common cover.

Mack Ianni [applied Cauchy’s formula to finite q-Pochhammer products](https://github.com/1337isnot1337/bsd-further/pull/612). Uniform convergence on the circle lets the identity pass to the infinite product and proves joint holomorphy for `|q| < 1`.

In [PR #613](https://github.com/1337isnot1337/bsd-further/pull/613), Mack Ianni extended each pure tensor factorization by setting the new factors to one. Two factorizations can then use the same finite set of sites. The shared-label sum runs over constant functions.

Mack Ianni [paired each term of the Dirichlet kernel with a conjugate in the same coordinate](https://github.com/1337isnot1337/bsd-further/pull/614). The squared norm expands as one sum, giving the concentration estimate directly.

Teran Upchurch [removed unused intermediate facts from 22 proofs and redundant case splits from three more](https://github.com/1337isnot1337/bsd-further/pull/615). For example, the specialization inequality for a quasi-additive map already holds for every real threshold, so the proof no longer treats nonpositive thresholds separately.

In [PR #616](https://github.com/1337isnot1337/bsd-further/pull/616), Mack Ianni covered the sphere by finitely many open hemispheres to show that the integrals of triangle support functions determine a finite Borel measure on the unit sphere. Triangles with one vertex at the origin suffice. A separation argument shows that their support functions span a uniformly dense subspace of the continuous functions.

Mack Ianni [maximized a feasible lower bound for each shift and proved it is an eigenvalue](https://github.com/1337isnot1337/bsd-further/pull/617). Each eigencone is invariant under the other shifts. Compactness gives a common eigenvector, and an intermediate rate gives the eventual growth bound on the orbit.

In [PR #618](https://github.com/1337isnot1337/bsd-further/pull/618), Mack Ianni expressed the defect in Legendre’s formula as the sum of the base-`p` digits divided by `p − 1`. This gives nonnegativity, and removing the units digit gives the recurrence.

Mack Ianni [grouped the absolutely convergent product of two Laurent series by total exponent](https://github.com/1337isnot1337/bsd-further/pull/619). For each exponent, the two supports leave only finitely many pairs of indices. Their sum gives the coefficient of the product.

In [PR #620](https://github.com/1337isnot1337/bsd-further/pull/620), Mack Ianni used reduction modulo the level to show that slashing by an integral matrix of determinant one preserves invariance at that level. For rational matrices the proof passes to a possibly deeper level. Sums, scalar multiples and slash operators preserve the defining conditions directly, including vanishing at rational cusps.

Mack Ianni [used the existing blend operation](https://github.com/1337isnot1337/bsd-further/pull/621) to show that convex combinations of prices preserve the Gate constraints. The error in the echo estimate depends affinely on the prices.

In [PR #622](https://github.com/1337isnot1337/bsd-further/pull/622), Mack Ianni applied the balance theorem for cones to separate the trimmed sets. Projection of a polyhedral cone now eliminates one generator at a time by comparing the lower and upper bounds on its coefficient.

Mack Ianni [built two complementary block projections and a swap](https://github.com/1337isnot1337/bsd-further/pull/623) for the four-matrix decomposition. Multiplying each gate by the involution gives `1 + N` with `N² = 0`, so `1 − N` supplies the inverse correction.

In [PR #624](https://github.com/1337isnot1337/bsd-further/pull/624), Mack Ianni used one identity for shifting a projected sequence. The backward shift scales the cell by `1/p`, and the `p`th power restores its size. Projecting the sequence gives the ghost components. The shift identity proves compatibility with `phi` and helps bound the support of the differential.

Mack Ianni [derived both small-dilation bounds from one variance estimate](https://github.com/1337isnot1337/bsd-further/pull/625). Evaluating the exponential moment at `w/s` gives a quadratic bound in `w` with the required cost at temperature `s`.

In [PR #626](https://github.com/1337isnot1337/bsd-further/pull/626), Mack Ianni obtained local Taylor convergence from the power series supplied by analyticity at the center. This eliminates a separate proof of differentiability on a ball.

Mack Ianni [applied the same cut argument to both blocks](https://github.com/1337isnot1337/bsd-further/pull/627) to factor their pairing. The proof of independence now computes the two event masses and the mass of their intersection with one formula.

### Pull requests 628–661

Mack Ianni [used functoriality of the tensor product for changes of scalars](https://github.com/1337isnot1337/bsd-further/pull/628). In basis coordinates, evaluation interchanges the basis index and the argument, which proves bijectivity.

In [PR #629](https://github.com/1337isnot1337/bsd-further/pull/629), Mack Ianni bounded the increment of a primitive of a nonincreasing function between the two endpoint rectangles. Summing these bounds gives the integral comparison and controls the error in quadrature.

Teran Upchurch [identified the information of an observation with the entropy of its law](https://github.com/1337isnot1337/bsd-further/pull/630). The bound for sparse observations now uses the size of the finite target directly. In [PR #631](https://github.com/1337isnot1337/bsd-further/pull/631), Upchurch applied the stable stack theorems to pairs and columns, obtaining additivity of the call in both cases without a separate induction on columns.

Mack Ianni [constructed covers by translating the fibers](https://github.com/1337isnot1337/bsd-further/pull/632). A single lift by the product of two scalars gives the required torsion point. In [PR #633](https://github.com/1337isnot1337/bsd-further/pull/633), Ianni composed the entrywise algebra homomorphism with the matrix unit action. This gives the additive laws directly and reduces the diagonal case to the action on a diagonal matrix.

Mack Ianni [read the triangle label equalities from the progression equation](https://github.com/1337isnot1337/bsd-further/pull/634). A single check of the three indices then gives constancy. In [PR #635](https://github.com/1337isnot1337/bsd-further/pull/635), Ianni lifted evaluation and the scalar map by the same argument on ghost components. Periodicity under taking powers gives the unit bound in the Teichmüller construction.

Teran Upchurch [described a chart as a pullback of its free chart](https://github.com/1337isnot1337/bsd-further/pull/636). The embedding and the identity map now use the same criterion for comparing cuts, degrees and arrows. In [PR #637](https://github.com/1337isnot1337/bsd-further/pull/637), Upchurch applied the stable stack results for the tautological chart to bundles. This gives additivity on intervals by setting the pressure to zero. The argument uses strictness, which the callers already assume.

In [PR #638](https://github.com/1337isnot1337/bsd-further/pull/638), Mack Ianni applied Cayley–Hamilton to the matrix on the chosen dual generators. The matrix specializes to zero, so its characteristic polynomial specializes to a monomial. The entropy argument now inducts on the number of low labels left, and the tag estimate counts mass and color coordinates in their original intervals.

Mack Ianni [used convergence to find a subgroup supported on a cofinite set](https://github.com/1337isnot1337/bsd-further/pull/639) inside any neighborhood of the identity. This avoids constructing a full basis of boxes. The two induction arguments now share a proof on the coordinates of a single point. OpenAI Codex and Cinna Davis made the product spacing consistent in both lemmas.

In [PR #640](https://github.com/1337isnot1337/bsd-further/pull/640), Mack Ianni bounded the number of steps needed to reach the clipping estimate. Each update reduces the bound on the deficit by `δ` at a cost of at most `p * δ`, preserving the budget.

Teran Upchurch [derived the formulas for how a carpet wire acts on cuts](https://github.com/1337isnot1337/bsd-further/pull/641) from the general results about direct and inverse images. Rank–nullity supplies the required identity.

Mack Ianni [approximated one tight point by points between shifts of the other](https://github.com/1337isnot1337/bsd-further/pull/642). The projection estimate bounds runaway by the distance to the approximating point, which tends to zero.

In [PR #643](https://github.com/1337isnot1337/bsd-further/pull/643), Mack Ianni evaluated the archimedean Mellin integral once for fields with equal multiplicities at infinity. Galois symmetry gives the common multiplicity in the zeta argument. In the Hecke argument all infinite places are complex.

Mack Ianni [proved finite character for the families used in positive saturation](https://github.com/1337isnot1337/bsd-further/pull/644). A finite test uses only finitely many family members. The Teichmüller–Tukey lemma gives a maximal family, and disjoint sets of fresh names bound the sum of the cardinalities of the power sets of the stages.

Teran Upchurch [used a single symmetric distance between cuts](https://github.com/1337isnot1337/bsd-further/pull/645), the sum of the two directed losses. The graph and product estimates now share the same laws for this distance. OpenAI Codex and Cinna Davis adjusted the spacing in the changed formulas.

In [PR #646](https://github.com/1337isnot1337/bsd-further/pull/646), Mack Ianni passed to the quotient by equality of keys. A permutation preserving the partition factors into a permutation of equal-sized classes and permutations within the fibers. This keeps the same layer bounds without choosing representatives.

Mack Ianni [proved the theta pencil trick by interpolation](https://github.com/1337isnot1337/bsd-further/pull/647). At a zero of the first section the second is nonzero. Subtracting a suitable multiple of the second section permits division by one theta factor. Repeating this step also handles repeated zeros.

In [PR #648](https://github.com/1337isnot1337/bsd-further/pull/648), Mack Ianni proved the web identities on dense products and then extended them by continuity. The prism is closed because its defining conditions are intersections of closed sets.

Mack Ianni [assigned each node of a recursive section a value that solves its problem whenever a solution exists](https://github.com/1337isnot1337/bsd-further/pull/649). The assembly argument builds products by inserting fresh labels. Swapping adjacent insertions lets the proof isolate a factor and show uniqueness.

Teran Upchurch [defined the intersection of cuts over an internal index set once](https://github.com/1337isnot1337/bsd-further/pull/650). Both uses now share the order bounds and the formula for adjoining one index. OpenAI Codex and Cinna Davis confined the transparency setting to the legality rule, where Lean needs it to infer the instance for the dependent function, and adjusted spacing in two calculations.

In [PR #651](https://github.com/1337isnot1337/bsd-further/pull/651), Mack Ianni showed that the defect kills samples of Mahler polynomials of degree below `m`. Interpolation at the last `m` nodes expresses the remaining columns in terms of the first `m` and keeps the right factor independent of the shift.

Mack Ianni [constructed quadrature weights from a partition of unity](https://github.com/1337isnot1337/bsd-further/pull/652). Convexity of a closed ball bounds the weighted error. Rescaling a vector field around a point also carries the weak divergence bound to its derivative.

In [PR #653](https://github.com/1337isnot1337/bsd-further/pull/653), Mack Ianni placed the socle in the intersection of two adjacent ideals. Comparing their indices gives the bound by cancellation. The two index inequalities in the duality argument also imply equality because their product is fixed. OpenAI Codex and Cinna Davis adjusted the spacing in the product formula.

Teran Upchurch [proved density of positive multiples of integer families once](https://github.com/1337isnot1337/bsd-further/pull/654). Rounding after scaling gives convergence in each coordinate. Combining two index sets lets both families use the same scale.

Mack Ianni [proved that complementary masks give complementary kernels](https://github.com/1337isnot1337/bsd-further/pull/655). Reconstruction and the comparison of frames now share this result. The approximation argument bounds the symmetric difference of the hypographs over the exceptional set.

Teran Upchurch [unified the definitions of an arc in a shell and its logarithmic share](https://github.com/1337isnot1337/bsd-further/pull/656). One telescoping argument extends a bound on short arcs to arbitrary arcs for a subadditive cost. OpenAI Codex and Cinna Davis adjusted spacing in the proof and its applications.

In [PR #657](https://github.com/1337isnot1337/bsd-further/pull/657), OpenAI Codex and Cinna Davis updated the name of the set membership lemma in the half-space test for the convex hull.

In [PR #658](https://github.com/1337isnot1337/bsd-further/pull/658), Mack Ianni used one expansion along a parabola in both conservation arguments. A secant back to the base point recovers the gain, and the same rational slope bounds handle the degree and the defect.

Teran Upchurch [computed the lift to the flag of a single cut once](https://github.com/1337isnot1337/bsd-further/pull/659). Evaluating that lift gives both the trace and the pairing with any other flag. OpenAI Codex and Cinna Davis spaced the rewrite lists in the shared proof and its callers.

Mack Ianni [computed the action of a shear directly on horizontal functions](https://github.com/1337isnot1337/bsd-further/pull/660). The shear and placement formulas share a coordinatewise adjoint identity, and composition gives the relative gauge formula.

In [PR #661](https://github.com/1337isnot1337/bsd-further/pull/661), Mack Ianni grouped the starts of the right component with its own test. Monotonicity preserves the mixed test, and the two shift arguments now share the cold step lemma. OpenAI Codex and Cinna Davis stated the delayed identity once for both wall proofs.

### Pull requests 662–685

Mack Ianni showed how to [choose one linear form for each oracle identity](https://github.com/1337isnot1337/bsd-further/pull/662). A polynomial bound on the union of the reader sets lets the same form evaluate both sides. This removes the filter of realizations.

In [PR #663](https://github.com/1337isnot1337/bsd-further/pull/663), Mack Ianni counted weak compositions whose chosen coordinate is at least `k` by subtracting `k` from that coordinate. Distributing each geometric tail over those compositions and subtracting consecutive tails gives a coupling that matches the geometric weights below the cutoff.

Mack Ianni [bounded displacement under a shear](https://github.com/1337isnot1337/bsd-further/pull/664) once for both additive and quasi-additive composition. A fixed-point estimate handles table lookup and controlled permutations. These estimates remove the auxiliary circuits used to compose bounds.

Teran Upchurch [shared the induction for 21 relations between finite totals](https://github.com/1337isnot1337/bsd-further/pull/665). One lemma pairs a product with a sum. Reading the first operation additively gives the case of two sums.

Mack Ianni [applied Mathlib’s snake lemma to the differential into cocycles](https://github.com/1337isnot1337/bsd-further/pull/666). Lifting coboundaries lets the connecting map descend to cohomology. The Mayer–Vietoris argument now adjusts representatives and glues them directly, eliminating the product complex.

Mack Ianni [combined the fourth roots before estimating the tail](https://github.com/1337isnot1337/bsd-further/pull/667). At grid depth the dimension and width cancel inside the logarithm. Monotonicity then gives the bound at the larger depth used for high strikes.

Teran Upchurch [proved the identity rules for images and preimages of cuts next to the composition rules](https://github.com/1337isnot1337/bsd-further/pull/668). The callers now use the same two lemmas. OpenAI Codex and Cinna Davis spaced the affected rewrite lists.

Teran Upchurch [took the ultralimit of weighted point masses](https://github.com/1337isnot1337/bsd-further/pull/669) in the compact space of probability measures. A regular measure with the same continuous integrals gives the model without first constructing a linear functional.

Mack Ianni [proved price monotonicity by matching site observations in one direction](https://github.com/1337isnot1337/bsd-further/pull/670). Each column of the resulting matrix has at most one nonzero entry. Matching in both directions gives equality.

Mack Ianni [glued internal witnesses on the two parts of a split](https://github.com/1337isnot1337/bsd-further/pull/671). This removes the retractions and their empty cases. The predicate test uses the truth value itself.

In [PR #672](https://github.com/1337isnot1337/bsd-further/pull/672), Mack Ianni removed one index at a time to prove both the pile identity and the comparison bound. The induction carries the bound on the bag of slots, avoiding a choice of representatives for partial sums. A separate lemma shows that slot totals commute with blending.

Mack Ianni [found a single support point that controls both integrals](https://github.com/1337isnot1337/bsd-further/pull/673). Suppose `g` is nonnegative on the support. For positive `F = |∫ f|` and `B = ∫ g`, a point where `2B|f| − Fg` is at least its mean supplies both estimates. When `B = 0`, `g` vanishes on the support. This removed the two-point decomposition and its transfer to the residue field. The later proof in [PR #735](https://github.com/1337isnot1337/bsd-further/pull/735) uses a maximizing point instead of a mean-value argument.

Teran Upchurch [proved submodularity of the restricted height cost and convergence to zero under the small-height hypothesis](https://github.com/1337isnot1337/bsd-further/pull/674). The receiving and transfer arguments now share both proofs.

Mack Ianni [paired a private row with the projection ranges on shared rows](https://github.com/1337isnot1337/bsd-further/pull/675). The blue range is the kernel of the red projection. Counting it and proving the read and write laws directly removes the construction with product projections.

For proof maintenance, Teran Upchurch replaced hand-written inductions with Mathlib’s closure lemmas in [23 proofs about sums and five about products](https://github.com/1337isnot1337/bsd-further/pull/676) and [22 proofs in RADCOM](https://github.com/1337isnot1337/bsd-further/pull/677), including finite joins and meets. The statements were unchanged. Later work in [PR #724](https://github.com/1337isnot1337/bsd-further/pull/724) and [PR #738](https://github.com/1337isnot1337/bsd-further/pull/738) removed two of these proofs, `ord_sum_gt` and `scoreWeightSum`.

Teran Upchurch [used Mathlib’s finite-sum bounds in 13 more proofs](https://github.com/1337isnot1337/bsd-further/pull/678). Eight use closure under addition and five use subadditivity. In the reef estimate, the subadditivity bound applies only to terms that satisfy the required predicate.

Theo7c and Claude Opus 5.6 [inverted orthogonal tangent sums block by block](https://github.com/1337isnot1337/bsd-further/pull/679). Orthogonality makes the two off-diagonal blocks vanish, so the block inverse formula has no Schur correction.

Theo7c and Claude Opus 5.6 [moved the adjugate across a dot product](https://github.com/1337isnot1337/bsd-further/pull/680) to prove Cramer duality even for singular matrices. The descent theorem still needs invertibility later in its proof.

Theo7c and Claude Opus 5.6 [used one histogram argument for ordinary and quantitative prices](https://github.com/1337isnot1337/bsd-further/pull/681). For a nonempty site type, the ordinary price is the unit-scale case with the identity relabelling. With no sites, every trial already satisfies the histogram condition. OpenAI Codex and Cinna Davis adjusted the layout of the shared proof.

Theo7c and Claude Opus 5.6 [restricted a polynomial to a line by induction](https://github.com/1337isnot1337/bsd-further/pull/682). A real polynomial is determined by its values, so the restriction gives the algebra map directly. The directional derivative needs only the first coefficient.

Theo7c and Claude Opus 5.6 [proved finite lattice independence for cuts](https://github.com/1337isnot1337/bsd-further/pull/683). For a finite family of pairwise disjoint events, each cut is disjoint from the join of the other cuts. The length formula for that join gives the bound on the sum of the lengths.

Teran Upchurch [used submonoids to prove closure under powers and natural multiples](https://github.com/1337isnot1337/bsd-further/pull/684) in 24 proofs. Two other proofs use `map_pow` for multiplicative maps. OpenAI Codex and Cinna Davis spaced the powers in the revised statements.

For module maintenance, trentmeta [moved the definition of `Square.TensorLift` next to the definition of tensor units](https://github.com/1337isnot1337/bsd-further/pull/685) in `Gauges`. OpenAI Codex and Cinna Davis scoped the field parameters to the definition and documented the extra norm condition in `TensorUnit`.

### Pull requests 686–700

Teran Upchurch [bounded the energy tails of slope laws directly](https://github.com/1337isnot1337/bsd-further/pull/686). Tails add under sums and scale with the mass. A bound on the dilation factor controls the tail at a rescaled cutoff. This avoids extracting limit laws along ultrafilters.

Teran Upchurch [used the same one-sided slope inequality in three arguments](https://github.com/1337isnot1337/bsd-further/pull/687). Negating the function gives the secant bound, and a contradiction gives the slope needed for freezing. The site comparison uses the inequality along a segment. OpenAI Codex and Cinna Davis removed two imports that only the earlier proofs needed.

Teran Upchurch [transported the telescoping sum along an order isomorphism with `Fin n`](https://github.com/1337isnot1337/bsd-further/pull/688). The shifted sums cancel there. Monotonicity of the lower endpoints gives disjoint steps.

Teran Upchurch [applied the existing induction over small measurable pieces](https://github.com/1337isnot1337/bsd-further/pull/689) to a profile and its height. The closure of the support times the height interval supplies the compact set.

Teran Upchurch [used the shared interval induction in five proofs](https://github.com/1337isnot1337/bsd-further/pull/690). Four arguments allow any sufficiently small step. The shortfall bound uses equal steps after a short initial interval. OpenAI Codex and Cinna Davis adjusted spacing in the density proof.

Mack Ianni [telescoped the changes in rate along a sequence of bisections](https://github.com/1337isnot1337/bsd-further/pull/691). Convexity compares increments of equal length, so the tangency proof no longer needs a separate Lipschitz estimate.

Mack Ianni [recorded the rank lost at each successive kernel constraint](https://github.com/1337isnot1337/bsd-further/pull/692). The kernel bound and the readout weights now use the same rank-nullity decomposition.

Mack Ianni [compared upper tails to prove the conditioning identity for slopes](https://github.com/1337isnot1337/bsd-further/pull/693). Splitting one law at a time while holding the other fixed avoids thickening sets and invoking inner regularity of measures.

Mack Ianni [moved the active legs to a single site](https://github.com/1337isnot1337/bsd-further/pull/694) to bound the deviation from a fixed tensor value. An ultrafilter gives pointwise convergence, and the limit theorem supplies the price laws. For insertion, cancellation on a product of nonzero tensors gives agreement on each factor.

Mack Ianni [reused Cash’s certificates for powers and rational scaling in XTrop](https://github.com/1337isnot1337/bsd-further/pull/695). The tactic builds a proof by squaring at half the exponent and multiplying by the original base for odd exponents.

Mack Ianni [eliminated the pivot direction from each linear form](https://github.com/1337isnot1337/bsd-further/pull/696). The reduced forms vanish on that direction, so a shift along it restores the chosen residue without changing the reduced values.

Mack Ianni [decoded packed exponents as products of quotients of powers](https://github.com/1337isnot1337/bsd-further/pull/697). The magnitude bounds now apply to the resulting field value directly, eliminating a second set of arithmetic proofs for unit witnesses.

Mack Ianni [proved that complementing a sign mask negates its predicate](https://github.com/1337isnot1337/bsd-further/pull/698). The contradiction proofs use this equivalence. The logarithm order table follows from strict monotonicity and sign reversal on negative inputs. The product tables use the multiplication sign rules.

Mack Ianni [expanded both orders of a fermionic product over the same matchings](https://github.com/1337isnot1337/bsd-further/pull/699). Induction on the reversed product avoided exchanging adjacent factors and interchanging contraction sums. The determinant argument in [PR #721](https://github.com/1337isnot1337/bsd-further/pull/721) later replaced the expansion. OpenAI Codex and Cinna Davis wrapped the sum in the annihilation formula.

Mack Ianni [used the Krull intersection theorem to bound the multiplicity of `u` in a nonzero class modulo `ξ`](https://github.com/1337isnot1337/bsd-further/pull/700). Once the factors of `u` are removed, the remaining factor is a unit because every nonunit belongs to `(ξ, u)`.

### Pull requests 701–711

Teran Upchurch [replaced six trade comparison interfaces with direct applications of the theorems](https://github.com/1337isnot1337/bsd-further/pull/701). Repeating a trade gives a victory at the total price. Closing that victory proves the comparison. The proof now lists the three outside inputs it uses.

Teran Upchurch [proved enlargement by applying its five steps in order](https://github.com/1337isnot1337/bsd-further/pull/702). Given a grove, the assignment step uses the center, tightness and window hypotheses and drops the fusion hypothesis. OpenAI Codex and Cinna Davis reconciled the Join counts for the six interfaces removed here and the six removed in the trade comparison.

Teran Upchurch [proved the pullback laws for label maps directly](https://github.com/1337isnot1337/bsd-further/pull/703). The workshop can use the laws without asking for a separate proof of all of them in an instance of `Enhanced`.

Teran Upchurch [applied the stable rank, raw diagram and extension theorems directly in renewal](https://github.com/1337isnot1337/bsd-further/pull/704). The proofs that use these three results now import them and state the hypotheses they need.

trentmeta [put the proof about base lanes next to the construction of the movie](https://github.com/1337isnot1337/bsd-further/pull/705). OpenAI Codex and Cinna Davis used it to prove directly that the stars generate. A base lane has zero deviation, so stacking on it just renames the axes. At width zero the pad realizes the original play, so its rank formula gives the needed rank without recomputing the rank of an action.

Teran Upchurch [used the shared sum lemma in twelve more proofs](https://github.com/1337isnot1337/bsd-further/pull/706). Eleven use `sum_rel` for two sums. The twelfth uses `prod_sum_rel` to compare a product with a sum, starting at one and zero.

Teran Upchurch [used the receiving and supply theorems directly](https://github.com/1337isnot1337/bsd-further/pull/707). The construction calls `C04.Join.exists_supply` with the inputs that previously went to `Join.C04.PairSupply`. This removes the intermediate declaration. The limit step uses `Sep.limitTrim` directly.

Teran Upchurch [applied the raw marker, unary rotation, collision, comparison and saturation results directly](https://github.com/1337isnot1337/bsd-further/pull/708). The callers use the five proofs without passing a separate class instance for each.

Teran Upchurch updated the Join checks and the signature generator in each of the six changes that removed interfaces. OpenAI Codex and Cinna Davis [integrated these eight changes](https://github.com/1337isnot1337/bsd-further/pull/710). They reconciled the provider lists for the receiving construction and the workshop, combined the counts for all 26 removed interfaces and adjusted spacing in the changed proofs. They also updated the descriptions of receivers and generic comparisons. At this merge, the abstract wiring used 255 upstream signatures. Both comparisons checked all 59 remaining Join declarations through `ShortRank`.

Mack Ianni [interpolated the scaled data once](https://github.com/1337isnot1337/bsd-further/pull/709). Division gives the low-degree values away from a finite zero set. A second section that is nonzero throughout the exceptional set recovers the remaining values together.

Teran Upchurch [replaced eight modularity interfaces with direct applications of their theorems](https://github.com/1337isnot1337/bsd-further/pull/711). In the 3–5 switch, one theorem supplies a new curve, and a second handles the exceptional case. OpenAI Codex and Cinna Davis adjusted spacing in the switch proofs.

### Pull requests 715–733

Almantas Zemblys (rEphEOn) and OpenAI Codex [compared prices by inclusion](https://github.com/1337isnot1337/bsd-further/pull/715). A small offset in the triangle approximation orders the two support functions. Monotonicity of price and continuity of Gaussian mean width then suffice in place of a separate Lipschitz bound for price.

Almantas Zemblys (rEphEOn) and OpenAI Codex [used a fixed order for the two frame estimates](https://github.com/1337isnot1337/bsd-further/pull/716). Orthogonality leaves the unprocessed eigenvectors fixed in the flatness argument. In the direction estimate, Cauchy–Schwarz bounds the sum of errors along one path from a matrix to its translate by the identity. OpenAI Codex and Cinna Davis adjusted spacing in the sums.

Mack Ianni [shared the order bounds for values and logarithms](https://github.com/1337isnot1337/bsd-further/pull/717) in the `oom` tactic. A monotone function on the naturals preserves minima and maxima, including at zero. Commuting the factors lets one pair of product bounds handle a numerical factor on either side.

Teran Upchurch [removed three transverse space classes](https://github.com/1337isnot1337/bsd-further/pull/718). The proofs for longitude, spots and the sun map are now ordinary lemmas. The Gaussian, graph and window constructions can call them without passing a transverse space instance through the final proof.

Mack Ianni [compared the absolute values of the two summands](https://github.com/1337isnot1337/bsd-further/pull/719). Once the larger term is on the right, the same estimate proves closure under addition for both growth relations. In the signed cone it also controls the sign of the sum.

Almantas Zemblys and OpenAI Codex [proved the midpoint inequality directly from shifted crossing](https://github.com/1337isnot1337/bsd-further/pull/720). If the best multiplier were larger than one, moving one endpoint towards the third vertex would improve the bound on every nearly worst triangle. Bisection gives the comparison at every fraction of a segment. This removes the arguments about sectors and rigidity of norms. OpenAI Codex and Cinna Davis adjusted spacing in the cost estimates.

Almantas Zemblys and OpenAI Codex [obtained both cuts from one four-point determinant](https://github.com/1337isnot1337/bsd-further/pull/721). Fixing the particle count and energy makes the triangular pairing from one-sided finite differences an identity. It also lets each output state carry the whole coefficient sum. Truncation gives one cut, and exchanging the apices gives the other. Comparing commuting dilations of the least energy cutoff supplies arbitrarily large feasible scales without an exact growth constant. This replaces the Wick expansion. OpenAI Codex and Cinna Davis adjusted spacing in the determinant, energy and finite difference formulas.

Mack Ianni [expressed a linear functional of a finite sample as a single linear combination](https://github.com/1337isnot1337/bsd-further/pull/722). The same calculation proves Gaussianity and lets the proof compare the laws of two processes.

Kian Stelovsky (kian1s) and OpenAI Codex [used one estimate for ordinary spacing and separation from weighted averages](https://github.com/1337isnot1337/bsd-further/pull/723). Increasing the weighted integer label gains at least 1,000 times the grid size. The offsets can cost at most eight times that size. The ordinary gap takes weights one and zero. When both weights are positive, equality of the first two weighted moments would give ab(i − j)² = 0 over the integers. This rules out a collision for distinct indices. OpenAI Codex and Cinna Davis adjusted the spacing of an index bound.

Almantas Zemblys and OpenAI Codex [bounded the order at the cusp using two evaluations](https://github.com/1337isnot1337/bsd-further/pull/724). At z = 6Ji/π, inversion gives E₂(−1/z)/z² = E₂(z) − 1/J. Choosing a large integer J away from the roots of a polynomial keeps the leading coefficient nonzero. The height bound then controls the tail without a Wronskian. OpenAI Codex and Cinna Davis adjusted the layout and a hyphen in the lemma comment.

Mack Ianni [used the cut equation to eliminate the mixed projection](https://github.com/1337isnot1337/bsd-further/pull/725). The parent and right projections both fix the right summand, so cancellation forces its left projection to vanish.

Mack Ianni [minimized the sum of scores truncated below at their mean](https://github.com/1337isnot1337/bsd-further/pull/726) with the total score fixed. If a score fell short by more than the allowed loss, the two spins would put one coordinate on opposite sides of the mean. Taking their midpoint would lower the sum, contradicting minimality.

Mack Ianni [integrated a cut’s affine score over a tail of the other slope law](https://github.com/1337isnot1337/bsd-further/pull/727). Each integral gives a rectangle score. Supermodularity controls the overlaps at finitely many rational thresholds, and dominated convergence gives the convolution bound without a binning error.

Almantas Zemblys and OpenAI Codex [compared the two scales using the score `max(T, 2T − s)`](https://github.com/1337isnot1337/bsd-further/pull/728). On a wall the excess over `T` is exactly the premium at strike `s`. Monotonicity of the response increments gives the upper estimate. This replaces the radial argument used for the thermal midpoint in [PR #561](https://github.com/1337isnot1337/bsd-further/pull/561). OpenAI Codex and Cinna Davis adjusted the spacing of pairs and products.

Almantas Zemblys and OpenAI Codex [shared the continuity and scaling proofs for pressure on an interval](https://github.com/1337isnot1337/bsd-further/pull/729). Once both barriers exceed a fixed value, the pressure lies between the constrained pressure and the pressure with both barriers at that value. Sending the common value to infinity gives the limit. OpenAI Codex and Cinna Davis spaced the pairs and powers in the two applications.

Almantas Zemblys and OpenAI Codex [chose an exact representative in the first grid](https://github.com/1337isnot1337/bsd-further/pull/730). Modularity gives the required equality after adjoining the auxiliary packet. The proof bounds each remaining step by one directed rank gap. The surrogate bound tightens from 10⁻⁹⁰ to 10⁻⁹⁸.

Mack Ianni [split a stable piece one coordinate at a time](https://github.com/1337isnot1337/bsd-further/pull/731). For a piece supported on one label per coordinate, a single differing label puts it in every other cell’s kernel. The same splitting argument proves stability and the complement law.

Mack Ianni [bisected the frequency interval in the triangle area formula](https://github.com/1337isnot1337/bsd-further/pull/732). The split point on the logarithmic scale is the logarithm of the mean of the endpoint frequencies. Each spread halves and the two masses add, so the upper and lower errors shrink by the same factor.

Mack Ianni [split off one independent coordinate in the total variation bound](https://github.com/1337isnot1337/bsd-further/pull/733). Restricting tuples to the coordinates already chosen gives a product law at each step. The extraction argument measures a bin by the probability that a good input falls into it. OpenAI Codex and Cinna Davis removed an unused simplification rule from the proof about the lightest bin.

### Pull requests 734–747

Kian Stelovsky and OpenAI Codex [bounded the discrete simplex moment by telescoping powers](https://github.com/1337isnot1337/bsd-further/pull/734). Taking the right endpoint costs at most one grid step per coordinate. Induction gives the bound without integrating over a cube.

Mack Ianni [used the same ratio for hyperreal and residue integrals](https://github.com/1337isnot1337/bsd-further/pull/735). A cutoff keeps the denominator positive at common zeros. The error from the cutoff adds up to half the absolute value of the first integral, so a single maximizing point gives the comparison.

Mack Ianni [divided a section by a Cartier section using exactness](https://github.com/1337isnot1337/bsd-further/pull/736). Vanishing on the divisor gives a lift of the degree-zero Čech cocycle. Gluing it produces the quotient without choosing pointwise quotients or comparing them at common generizations.

Mack Ianni [read the integer logarithm proof from the tree of its sum](https://github.com/1337isnot1337/bsd-further/pull/737). Each leaf uses the power law. Each branch uses the logarithm of a product. This replaces the separate queue of multiplications and their arithmetic certificates.

Almantas Zemblys and OpenAI Codex [bounded the cost of opposite switches on a four-site board](https://github.com/1337isnot1337/bsd-further/pull/738). A shared selector lets the two centers change basis together. Alternating increases of the two penalties give a telescoping sum. Short gates bound every term after the first. The box volume bounds the first term, so the difference between the diagonal costs gives a lower bound on that volume. The panel argument needs only this four-site bound. Proving it directly allowed them to remove all 20 Prism modules that handled the general Gaussian calculation. The same refinement of a selector also supplies conditional shared labels. The change removes three file-wide transparency overrides. Four local `erw` calls handle the relation on optional values and the score identities for products and powers. OpenAI Codex and Cinna Davis spaced the formulas and tuple patterns.

Mack Ianni [built the equality proof for `wt` one application at a time](https://github.com/1337isnot1337/bsd-further/pull/739). Lean’s simplifier composes the equalities and lifts them through binders. Only explicit data arguments on which later arguments do not depend can change.

Mack Ianni [identified all the maximizing cuts of a slice by pullback](https://github.com/1337isnot1337/bsd-further/pull/740). Every score shifts by the same amount. Monotonicity carries the greatest and least maximizers to their counterparts without a separate comparison of lengths. OpenAI Codex and Cinna Davis moved the two regularity lemmas before the length assumption, which neither proof uses.

Mack Ianni [derived three lattice identities and the quadratic remainder bound from the other metric laws](https://github.com/1337isnot1337/bsd-further/pull/741). Sorting gives a projection inequality. The quadrilateral inequality forces equality on both diagonals. Testing the old join against the shifted one and conversely bounds the remainder by the square of the shift.

Mack Ianni [used order limits to keep a limit inside its interval](https://github.com/1337isnot1337/bsd-further/pull/742). Meeting an external upper bound with the top endpoint gives a constant comparison inside the interval. Local cuts below a given cut already form a rank lattice, so its completeness applies directly.

Teran Upchurch [called the gauge, roller, amplification, modularity and form theorems directly](https://github.com/1337isnot1337/bsd-further/pull/743). This removes four classes and the instances that supplied their only proofs in the modularity argument. OpenAI Codex and Cinna Davis spaced two tuple patterns.

Mack Ianni [characterized admissible bids by the submonoid they generate](https://github.com/1337isnot1337/bsd-further/pull/744). In a maximal menu, any product after adjoining a bid is a power of that bid times an old one. To prove additivity, splitting an accepted bid just below one factor’s price forces acceptance of the remainder on the other factor.

Mack Ianni [bounded each directed length by the height on the left](https://github.com/1337isnot1337/bsd-further/pull/745). The difference is a nonnegative colength. This one estimate gives integrability and vanishing outside the radial interval, including for negative displacements.

Mack Ianni [constructed a masked global matrix with one approximation](https://github.com/1337isnot1337/bsd-further/pull/746). Adding the duration times the zone indicator to a degree-zero bill bounds the approximation error inside the zone and the approximating matrix itself outside. For negative durations, the zero-duration estimate suffices. OpenAI Codex and Cinna Davis spaced the subtraction in the bound.

Mack Ianni [used a weighted quadrilateral inequality for the rank circuit gradient bound](https://github.com/1337isnot1337/bsd-further/pull/747). Testing the envelope a short way along the segment to the comparison point gives a single estimate for all positive parameters. A counterexample would have bounded loss, so taking standard parts and sending the step size to zero rules it out.

### Pull requests 748–759

Mack Ianni [derived displacement from the origin by setting both starting points to zero in the pair convolution formula](https://github.com/1337isnot1337/bsd-further/pull/748). This saves a separate independence proof on a maximal flat. The characteristic function of a replicated point follows from the formula for a pair, since replicating zero gives zero. The whitening proof no longer needs the recognition, cut or score hypotheses. OpenAI Codex and Cinna Davis changed two local bindings to avoid inlining the product displacement proof.

Teran Upchurch [proved the axis zone facts directly](https://github.com/1337isnot1337/bsd-further/pull/749). The dimension and inclusion theorems already hold for each run. Applying the cable bound at scale one gives spool containment. This removes the `Starry` assumption from launch and the corresponding field from an engagement. OpenAI Codex and Cinna Davis spaced the commas in four changed lines.

OpenAI Codex and Cinna Davis [removed an overlapping instance from the C06 transfer proof](https://github.com/1337isnot1337/bsd-further/pull/750). The optimization step needs the wall freezing laws. Its caller already has them through `WallTheory` and `WallDetTheory`. This also removes two providers from the Join construction of the stage.

Mack Ianni [shifted the two endpoint strikes by opposite amounts](https://github.com/1337isnot1337/bsd-further/pull/751). A bound on the change of the test degree preserves optimality at the shifted strike. Monotonicity then gives both tails. The linear system uses the inverse of the positive definite matrix, and the unary maps reuse the Hermitian pull and push identities.

Mack Ianni [used a common frame for a path and its four probes](https://github.com/1337isnot1337/bsd-further/pull/752). Orthonormality picks out each probe’s coefficient in this frame. The square identity follows by applying the single-edge identity with label one, contracting at the repeated point and cancelling the factor of minus two.

Mack Ianni [split a product of decks at one coordinate](https://github.com/1337isnot1337/bsd-further/pull/753). Projecting onto the remaining coordinates forgets the old value. Pairing them with a fresh independent copy and reassembling the tuple gives the coordinate update.

Mack Ianni [constructed the packing support by induction on the bits of a rotation](https://github.com/1337isnot1337/bsd-further/pull/754). Each step adds the new rows and the auxiliary rows used to splice them. The auxiliary rows return in a different order, so their contributions to the mean cancel. The same induction bounds the size of the support and the accumulated error.

Mack Ianni [chose separate rational approximations for the two shrinking chambers](https://github.com/1337isnot1337/bsd-further/pull/755). Both chambers use a common positive scale that tends to zero. This scale cancels in the two ratios, so the square roots can be approximated from below at independent rates.

Mack Ianni [used the complex linear span of the tests](https://github.com/1337isnot1337/bsd-further/pull/756). Products and conjugates are already tests, so the span is the generated star algebra. Stone–Weierstrass gives approximation on the compact image. For injectivity of the pushforward, Tietze extension gives an exact test on a compact set that determines the difference of the functionals. OpenAI Codex and Cinna Davis spaced a comma in the relocated definition of `Amp.linear`.

Mack Ianni [projected onto the identity coordinate of the orbit map](https://github.com/1337isnot1337/bsd-further/pull/757). When the orbit map is bijective, the conjugate projections sum to the identity. On a fixed vector this gives a preimage under the sweep. For trace-zero matrices at the prime three, injectivity and equal cardinalities give the needed bijection.

Mack Ianni [computed the staircase mass from the jumps of the test flag](https://github.com/1337isnot1337/bsd-further/pull/758). Every jump lies in the window. The cuts decrease as the prefixes grow, so the shingle lemma gives coverage and expresses the mass as a sum of weighted drops in cut length. The ladder identities sum these drops without an extra grid of endpoints.

Mack Ianni [proved a single midpoint identity for pairings on velocity planes](https://github.com/1337isnot1337/bsd-further/pull/759). It gives the coordinate formula, linearity for piecewise affine labels and the pairing with a nonnegative half difference. When the half difference vanishes, pairing with the unit gives equal traces. Strict trace monotonicity then settles the order comparison.

### Pull requests 760–779

Mack Ianni [summed the spectral weights over the dyadic shells that occur](https://github.com/1337isnot1337/bsd-further/pull/760). The packet count and the mass bound give a geometric sum with a linear factor. Bernoulli’s inequality then gives the inverse-square bound. For the growth estimate, the excess over a quadratic bound is eventually nonpositive, so one constant covers the remaining shells.

Mack Ianni [used one budget estimate for all three hard steps](https://github.com/1337isnot1337/bsd-further/pull/761). A common upper bound controls the two errors at each step. In the soft argument, the transfer either reaches the threshold or permits clipping. At least one alternative occurs at arbitrarily large widths, and a zero threshold rules out clipping. OpenAI Codex and Cinna Davis adjusted the spacing in two soft bounds.

Mack Ianni [reduced a placement on arbitrary sites to a finite challenge](https://github.com/1337isnot1337/bsd-further/pull/762). The finite grid includes zero, the distance witnesses and the supports of the objects under test. Reindexing preserves the prices needed for the bounds. The fence proof can now use the identity placement directly.

Almantas Zemblys and OpenAI Codex [kept each fixed wire on the three knots of its own leg](https://github.com/1337isnot1337/bsd-further/pull/763). The induction now uses at most three sites per moving leg, even in an infinite ambient space. That saves a change of price and a separate transport of the splits. The grid proof bounds the volume of each lifted leg and cancels the amplification after interpolation. OpenAI Codex and Cinna Davis adjusted the spacing of the bounds and decompositions.

Teran Upchurch [proved the bounds on literal multipliers directly](https://github.com/1337isnot1337/bsd-further/pull/764). Sixty-eight files can now use the proofs for powers, substitutions, walls, deck translations and coordinate pencils without assuming them. Stationary multipliers still have zero cost under the level and bridge hypotheses. OpenAI Codex and Cinna Davis spaced the wall cost formula.

Teran Upchurch [made the six coordinate matrix bounds and eighteen horizontal realization laws available as theorems](https://github.com/1337isnot1337/bsd-further/pull/765). In particular, the transfer proof now calls the two image bounds directly. It still needs the matching and horizontal wall results. OpenAI Codex and Cinna Davis adjusted spacing in the proofs.

Teran Upchurch [removed the assumption of fourteen marker laws](https://github.com/1337isnot1337/bsd-further/pull/766). The proofs use the horizontal substitution formulas for pullbacks and deck translations. Three compatibility laws also drop the tower laws they never used. At this stage the Join checker expected 249 upstream interfaces and 55 declarations. OpenAI Codex and Cinna Davis adjusted spacing in the marker and deck formulas.

Teran Upchurch [removed three interfaces for modular symbols](https://github.com/1337isnot1337/bsd-further/pull/767). The parabolic and finiteness arguments use the existing results directly. The proof of Ihara’s lemma now supplies the localized statement wherever the two spherical vectors must vanish.

Teran Upchurch [removed seven interfaces for elliptic coordinates, function fields and Kummer classes](https://github.com/1337isnot1337/bsd-further/pull/768). The coordinate proofs now sit beside the elliptic definitions. The function field uses its natural action directly, so the definition no longer needs a fallback action. The proof of descent still uses horizontality and a nonzero level. OpenAI Codex and Cinna Davis adjusted spacing in the formulas and tuple patterns.

Kyle Reagle and Claude Opus 5.6 [proved that restriction preserves distance zero](https://github.com/1337isnot1337/bsd-further/pull/769). To swap the factors of a tensor, write each predicate as a restriction of a projected atom. Move the restrictions outside the product and swap the atoms there. This gives equality in the metric space without a common upper bound for the two orders. The continuity proofs for extending identities from the dense predicates now use `fun_prop`.

Kyle Reagle and Claude Opus 5.6 [automated the transfer of 68 laws to rendered plates](https://github.com/1337isnot1337/bsd-further/pull/770). The new `transfer_page` tactic matches variables and hypotheses one at a time before using the existing search on the conclusions. For example, `getLensPage` transfers the surjectivity of the two lens maps directly. The dimension and kernel estimates remain explicit. Three maps into products now share the coordinate argument, and the local `legal_up` tactic handles ten legality proofs.

Almantas Zemblys [bounded the logarithmic losses in the beacon and marker estimates with one dyadic inequality](https://github.com/1337isnot1337/bsd-further/pull/771). For a sufficiently large integer m, fifty factors of 100m and a coefficient of 10¹²⁰ fit below 2ᵐ. This also covers the later steps of the beacon chain. A single conversion expresses the negative decimal powers of the scale as reciprocals of integer powers.

Almantas Zemblys [used one lower bound on the thermal packing scale](https://github.com/1337isnot1337/bsd-further/pull/772). Fourteen proofs now use the existing `mcash` tactic to compare powers using 2²⁰ ≤ P and the local bounds on quantities such as the step count or the logarithm. The estimates on the prediction error and the total penalty retain their original exponents.

Teran Upchurch [replaced the exact window model interface with two direct theorems](https://github.com/1337isnot1337/bsd-further/pull/773). A window with corners has an exact model. For synchronized cells, the matrix images and preimages preserve the synchronization relation. The glass and cylinder proofs now use these results directly, so the casting proofs no longer carry an extra assumption. This reduces the expected interface count in the Join check to 248.

Almantas Zemblys [replaced one large tensor offer with a finite menu of offers](https://github.com/1337isnot1337/bsd-further/pull/774). Each offer pays for the same tiles and one repeated edge, so the largest displacement sets the charge. A finite alphabet keeps the extra cost per copy small. Coupling the shifts in the grid average gives a simultaneous bound on the stencil prices. OpenAI Codex and Cinna Davis spaced the calculations and combined this construction with Mack Ianni’s finite support argument in #762. The proof adds the edge tests after reducing to finitely many sites.

Teran Upchurch [removed the separate assumption that the tunnel tariff laws hold](https://github.com/1337isnot1337/bsd-further/pull/775). The tube construction now uses the proofs for each region directly. A legal family provides the required bounds on the family of bars. The vertical expense bound still controls the cost, and the station supplies the wealth estimate.

Almantas Zemblys and OpenAI Codex [generated legality proofs for 1,226 definitions and abbreviations](https://github.com/1337isnot1337/bsd-further/pull/776). The new `legal_def` attribute fixes the specified initial parameters, unfolds the definition and calls the existing solver. It registers a theorem that callers can also use by name. This saves repeated proof code across 543 modules. Definitions whose bodies are hidden still need separate proofs. OpenAI Codex and Cinna Davis adjusted the layout.

Teran Upchurch [used the tensor pressure formulas directly](https://github.com/1337isnot1337/bsd-further/pull/777). The cylinder proof gives the formulas for a spectator on either side. For example, when the spectator is neutral, the cap of the product cut is the cap of the active cut multiplied by the spectator’s rank. The same geometric hypotheses suffice. Removing the separate pressure assumption reduces the expected number of retained Join interfaces from 248 to 247.

OpenAI Codex and Cinna Davis [fixed two cases in proof search](https://github.com/1337isnot1337/bsd-further/pull/778). Budget lowering stops if it reaches the same goal again, including through a different spelling of the budget. It still follows the first available edge and tries at most 64 distinct targets. The legality tactic now accepts a matching hypothesis introduced by a binder before reporting a cycle. Both tactics retain the existing mathematical rules.

OpenAI Codex and Cinna Davis [cleared the denominator in the secant comparison](https://github.com/1337isnot1337/bsd-further/pull/779). The one-sided slope estimate gives the strict bound directly. Multiplying by the positive step length leaves a linear inequality and avoids a diagnostic from the arithmetic tactic. This uses the same segment theorem and assumptions as #687.

### Pull requests 780–790

Teran Upchurch [used the restriction laws for strong extensions directly](https://github.com/1337isnot1337/bsd-further/pull/780). A strong extension carries restriction families to restriction families. Conversely, if the image is a restriction family, the source table must still be valid to apply the converse. The lifting proof obtains validity from fullness. Dropping the separate transport assumption reduces the expected number of retained Join interfaces from 247 to 246.

Teran Upchurch [used the echo theorem directly](https://github.com/1337isnot1337/bsd-further/pull/781). For every sufficiently slow infinite parameter, the flags are ideal displacements and the echo conditions hold. The tour proof now chooses a parameter that also satisfies its prize bound and obtains both conclusions at once. The coherent center and illumination hypotheses remain.

Teran Upchurch [removed a separate assumption for four restriction-family laws](https://github.com/1337isnot1337/bsd-further/pull/782). For example, the joint length calculation gives maximal evaluation at full rank. The other three proofs supply sharpness after completion, overlap for two bands and the collision bound for three. Callers use these proofs directly.

Teran Upchurch [derived the kernel laws from a valid phase family](https://github.com/1337isnot1337/bsd-further/pull/783). For instance, the kernel bound on distance gives the corresponding bound for the associated tape. He then [used the profile slot laws directly](https://github.com/1337isnot1337/bsd-further/pull/784). The collision argument recovers the charge as a limit of adjusted heights and uses the effect of translation on that charge. The limit requires a full restriction family and a profile contained in the box profile. Together with the four restriction-family laws, these changes remove three further interfaces from the Join check.

Teran Upchurch [used the proof of production directly](https://github.com/1337isnot1337/bsd-further/pull/785). The three-card square gives a legal family of responses. Rounding the inputs and extracting the outputs now yields a legal family directly, with the production guarantees at each ready input. The proof still needs testability and legality of the inputs.

Teran Upchurch [used the board award theorem directly](https://github.com/1337isnot1337/bsd-further/pull/786). Once the marked board is valid and the anchor pays, the grid minimizers give reference outcomes with both the individual and joint bounds. The tour proof no longer needs a separate instance for this step. Cinna Davis and OpenAI Codex merged the two earlier changes into the branch, preserving the checked board proof.

Teran Upchurch [defined the evaluations of each place by the compact space already constructed for it](https://github.com/1337isnot1337/bsd-further/pull/787). Under a map preserving places, restriction is continuous and surjective and carries the target law to the source law. The proof uses compactness and full support. The choice of a restriction map remains. The evaluation space itself no longer needs a separate existence assumption.

Kian Stelovsky, with help from OpenAI Codex, [reduced the number of rows needed to rule out a feasible cost](https://github.com/1337isnot1337/bsd-further/pull/788) from `R^(2 + 20T)` to `R^(2 + 9T)`. A cyclic shift assigns each task a block of `R³` samples. Conditional on the shift, the samples for different tasks are independent. Each replacement preserves the expected value of the tangent test and changes each conditional hit probability by at most `R⁻³`. The identity `v² = (2v − u)u + (v − u)²` limits the increase in mean square error to `R⁻⁶` per replacement, even when the distribution changes. At most `R⁴` replacements give a total of at most `R⁻²`. The existing caller still uses the original bound.

Kian Stelovsky, with help from OpenAI Codex, [tightened the finite prediction bounds](https://github.com/1337isnot1337/bsd-further/pull/789). Taking `d` permutations, their inverses and the diagonal bounds every degree by `2d + 1` without trimming vertices. Swapping a single image gives the probability bound for missing a rectangle. For prediction, each matching pair belongs to just one signal cell. Minimizing the error in each cell and applying Cauchy–Schwarz over signals and then sources gives a mean error bound of `√(mr)` for `m` signals and total risk `r`. This permits smaller choices of the degree used in the localization exponent. The parameter selection theorem still asserts existence and the prediction theorem retains its edge hypothesis.

k-irona [combined eight rules for the positivity tactic](https://github.com/1337isnot1337/bsd-further/pull/790). The extension checks the real type and order instances once, then applies the existing lemma for the requested quantity. The band width, both frequency endpoints, their difference and the average frequency are strictly positive. A box may have zero thickness, so the tactic gives nonnegativity for thickness, mass and volume. For example, the upper depth bound uses the nonnegative thickness together with the strictly positive upper frequency.

### Pull requests 791–801, 803, 805–818 and 820–823

k-irona [removed the second draw from the proof of fresh quotes](https://github.com/1337isnot1337/bsd-further/pull/791). The supplied draw already reads the requested labels. On each primitive slot, offering a block and then masking it gives the same exact test as supplying it directly. Pairing with the unchanged background preserves the price. The argument still needs a fitting context and a fresh supply disjoint from the trace. This removes the remaining use of the masking helpers in `IPC.Mask`.

k-irona [used the twist from the lift bill directly](https://github.com/1337isnot1337/bsd-further/pull/792). The twisted flight preserves both bounds, so the same induced map works in the shadow argument and the square of projections. Injectivity identifies the two lifts. This removes the three intermediate lemmas in `Rebase.Tide`.

Theo7c and Claude Opus 5.6 [compared slope laws directly](https://github.com/1337isnot1337/bsd-further/pull/793). Integrating the tail between two strikes gives the difference in call prices, including for laws of unequal mass. A uniform bound on call prices with linear growth controls the convolution, using the mass of the other factor and its integral of the absolute distance from the strike. This removes the detour through quantiles.

Theo7c and Claude Opus 5.6 [replaced the five-by-five determinant in the quaternionic Casimir proof](https://github.com/1337isnot1337/bsd-further/pull/794). A four-edge Plücker identity works over a commutative ring without cancelling 12. Orthogonality removes the paired terms. The four-step trace supplies the two remaining loop moments. The Casimir theorem now uses the standard quaternion basis, as its callers already did. The frame itself remains generic.

Theo7c and Claude Opus 5.6 [constructed the two endpoints of a chord from a matrix and its inverse](https://github.com/1337isnot1337/bsd-further/pull/795). In an adapted frame, each leading direction mixes with a separate spare direction. The endpoints then have the same prescribed leading block and their midpoint is the identity. Returning to the original frame gives the desired midpoint, provided the prescribed block dominates the original leading block.

Theo7c and Claude Opus 5.6 [read the action and entry bounds of a Berth lift from its block form](https://github.com/1337isnot1337/bsd-further/pull/796). The vector has zero entries on the complementary block. For the bounds, the only extra diagonal values to consider are one and the exponential of the fee.

Theo7c and Claude Opus 5.6 [tested positive definiteness by congruence with the triangular LDL factor](https://github.com/1337isnot1337/bsd-further/pull/797). Its determinant is one, so it has full rank. The remaining condition is positivity of the diagonal pivots. This also handles singular nonnegative inputs.

Theo7c and Claude Opus 5.6 [shared a mean value argument between two tail estimates](https://github.com/1337isnot1337/bsd-further/pull/798). Subtracting a linear function at the maximal legal slope gives the weighted squared-tail bound and the comparison of trails at zero. Taking both weights equal to one gives the assembly error bound.

Theo7c and Claude Opus 5.6 [composed existing emissions](https://github.com/1337isnot1337/bsd-further/pull/799) to bound the quotient from above and the kernel from below. In each direction, projecting after the corresponding inclusion gives the identity. This saves two separate limiting arguments.

trentmeta [proved the dyadic parameter identities once](https://github.com/1337isnot1337/bsd-further/pull/800). Specializing the power, real-cast and positivity formulas gives the facts for `D`, `d` and `W` with the original exponents.

trentmeta [proved in `Chip.Book` that mapping a book maps its set of pairs](https://github.com/1337isnot1337/bsd-further/pull/801). The same lemma now applies to the pricing and transport arguments that previously used three local copies.

OpenAI Codex and Cinna Davis [removed three assumptions from the Gaussian lift](https://github.com/1337isnot1337/bsd-further/pull/803). After [the displacement proof changed](https://github.com/1337isnot1337/bsd-further/pull/748), whitening no longer used recognition, cuts or scoring. The relay, tower, trimming and landing arguments can all use the smaller set of assumptions. The Join comparison checks the three former inputs in order at the Gaussian lift. Casting still uses all three.

k-irona [bounded matrix transport along one translated path](https://github.com/1337isnot1337/bsd-further/pull/805). Summing the edge errors over the translates gives a path whose endpoint values are close. Lipschitz bounds then control the two corrections back to the original endpoints. Choosing the mesh directly from the interval and error margins removes a separate continuity argument.

k-irona [rotated the three coordinates of a graph cylinder](https://github.com/1337isnot1337/bsd-further/pull/806) using a block swap and reassociation. The projection gives the composite graph in reverse order. A binary swap restores the usual order and preserves the degree. All nine implementations of the chart laws can now omit the separate rule for exchanging the last two coordinates.

k-irona [separated the two finite suprema in a Minkowski sum](https://github.com/1337isnot1337/bsd-further/pull/807). Projection is additive, so each summand can be moved outside the supremum over the other set. This proves additivity of the support function without choosing maximizing points.

k-irona [used one quotient decomposition for the dyadic chart](https://github.com/1337isnot1337/bsd-further/pull/808). The same equivalence counts the four cosets and gives the translation on each copy. In the chart construction, injectivity and the known cardinalities already give surjectivity.

Mack Ianni [combined sign restrictions on proportional polynomials in `lcash`](https://github.com/1337isnot1337/bsd-further/pull/809). Reversing signs for negative multiples puts the restrictions on the same polynomial. Their intersection either rules out simultaneous failure or gives the original sign witnesses. The two logarithm bounds now share the same split at equality.

Mack Ianni [evaluated packed monomials directly in the field](https://github.com/1337isnot1337/bsd-further/pull/810). Equal packed exponents and the bound on carries identify matching digits. When the product is a unit, each factor is a unit and the matching powers cancel. The upper bound handles zero separately, so the decoder no longer has to replace zero coordinates with units.

Mack Ianni [restricted surface sections directly to a path](https://github.com/1337isnot1337/bsd-further/pull/811). Membership of each path point determines the map into the selected set. Six individual theorems replace two records of section laws. Interchanging the two finite sums proves the projection claim without a separate induction.

Mack Ianni [derived the height and horizontal increment of a Burke cell together](https://github.com/1337isnot1337/bsd-further/pull/812). One variance estimate now controls the upper deviation at the exit and the lower deviation of the rain input.

k-irona [used the nonvanishing Gram product of a nonzero quaternionic row](https://github.com/1337isnot1337/bsd-further/pull/813) to construct its pseudoinverse. This removes a separate sum of squares argument. In the induction, orthogonality cancels the projection term when the residual is expanded.

k-irona [grouped window coordinates by a linear equivalence](https://github.com/1337isnot1337/bsd-further/pull/814). Pulling back a product submodule transfers the window property. The concrete quotient construction uses the standard formula for the inverse image of a sum under a surjective linear map.

trentmeta [proved that a stable cut preserves a flow on both the subobject and the quotient](https://github.com/1337isnot1337/bsd-further/pull/815). The two restrictions share one proof of the flow laws. Each supplies the laws of its induced maps, and stability gives the equality needed for sharpness.

Mack Ianni [clipped velocities to a bounded mesh](https://github.com/1337isnot1337/bsd-further/pull/816). Outside the interval the error grows at most linearly with the distance to it. Accuracy and lag now share a squared tail estimate, removing the fourth moment and its series argument.

Mack Ianni [subtracted half the diagonal error on each side of the averaged cocycle](https://github.com/1337isnot1337/bsd-further/pull/817). The two corrections at the middle index add up to the full error there. This lowers the defect bound from 72 to 28 times the square of the starting defect. Equality of the two densities also removes a second rejection penalty. Cinna Davis and OpenAI Codex updated the deprecated conditional lemmas.

Mack Ianni [assembled bounded scripts from lists of operations](https://github.com/1337isnot1337/bsd-further/pull/818). Concatenation adds lengths and multiplies signs. Identity operations fill any remaining time. The worker proof uses the indicator of a valid call and the uniqueness of the winning witnesses to evaluate the sums. Cinna Davis and OpenAI Codex updated the deprecated list lemma.

k-irona [used local uniqueness to rule out a singular point of the Weierstrass cubic](https://github.com/1337isnot1337/bsd-further/pull/820). Vanishing of the derivative of the Weierstrass function and its own derivative would force both to vanish to every order. This contradicts the isolated zeros of the first derivative. Clearing the double pole also gives a local extension of the reciprocal.

k-irona [combined the fourth roots in the Beacon fee estimates](https://github.com/1337isnot1337/bsd-further/pull/821). One polynomial bound on the width now controls both applications. Writing the grid size as a power of two bounds the two logarithms together.

k-irona [derived cut insertion by applying the modular law twice](https://github.com/1337isnot1337/bsd-further/pull/822). Distributivity for the rectangle inside the ambient join gives the intermediate equality. Monotonicity on each real coordinate also gives preservation of the minimum without a case split.

Mack Ianni [derived the left bending identities by swapping the tensor output factors](https://github.com/1337isnot1337/bsd-further/pull/823). The linear equivalences transport image witnesses and induce order isomorphisms that preserve joins. The substitution argument now lifts the identities on tiles to equalities of models.

### 114 pull requests merged through 95266c96

#### Victor Hugo Vianna Silva (victorvianna)

* <https://github.com/1337isnot1337/bsd-further/pull/819> Exposed the extended distance laws and the geometry of each finite-distance component directly. The component operations now agree with the ambient ones by definition.

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/824> Used monotonicity and submodularity on the same intersection, then cancelled a positive factor to prove subadditivity. One translation bound covers both directions.
* <https://github.com/1337isnot1337/bsd-further/pull/826> Selected the one surviving row of the matrix product before summing. Only the matrix unit that selects that row needs to commute with the entries.
* <https://github.com/1337isnot1337/bsd-further/pull/835> Projected each summand onto the marker block of a common valid frame. Its auxiliary axes miss this block, so restriction commutes with the sum.
* <https://github.com/1337isnot1337/bsd-further/pull/840> Rounded a multiple of the argument up to an integer and bounded the error by the value at one. Amortizing the bound for both signs gives the affine rate.
* <https://github.com/1337isnot1337/bsd-further/pull/841> Chose a single Behrend scale where the quadratic gain from a putative width gap exceeds the constant and linear costs.
* <https://github.com/1337isnot1337/bsd-further/pull/842> Constructed each finite ghost subring together with its membership criterion by induction. The criterion also shortens the proof for the Teichmüller lift.
* <https://github.com/1337isnot1337/bsd-further/pull/843> Clipped the fine bin endpoints one tolerance beyond the fence. This enforces both slope bounds while reducing the number of tile cuts from six to four.
* <https://github.com/1337isnot1337/bsd-further/pull/844> Varied the residue digits of each Gaussian alphabet element while fixing its kernel component. Inverse shifts give bijections between the fibers of the enlarged set.
* <https://github.com/1337isnot1337/bsd-further/pull/845> Recorded the two endpoints in the typing relation for a wire. Evaluation, composition and multiplication descend through the quotient without a separate choice of representatives.
* <https://github.com/1337isnot1337/bsd-further/pull/847> Adjoined the approximation error to put the numerator and denominator in one degree. The common power bound applies to the entire column.
* <https://github.com/1337isnot1337/bsd-further/pull/856> Constructed quaternion gauge transport with a linear left inverse and equality of the path Gram matrices. Spanning path evaluations determine the resulting map.
* <https://github.com/1337isnot1337/bsd-further/pull/859> Derived the scaling law for the core from translation and invariance of the origin. The horizontal identities on a line also give reflexivity.
* <https://github.com/1337isnot1337/bsd-further/pull/861> Used the same singleton gate for seeds and wires, and pulled a window back along injective evaluation at a sample. OpenAI Codex and Cinna Davis applied the unit law before evaluating the identity gate.
* <https://github.com/1337isnot1337/bsd-further/pull/863> Restricted evaluation to the range of the constant functions for the Riesz extension. Additive closure and the sum law for homomorphisms handle repeated tests.
* <https://github.com/1337isnot1337/bsd-further/pull/864> Represented cuts by monomorphisms in the abelian envelope. Factoring the identity through the first projection of a graph supplies a section and hence the lift.
* <https://github.com/1337isnot1337/bsd-further/pull/866> Used one section bound indexed by a set of places. The empty set recovers the global test and a singleton gives the local test.
* <https://github.com/1337isnot1337/bsd-further/pull/870> Interpolated at one zero of a theta section and divided by the corresponding factor. Induction on degree now proves the pencil result without factoring the entire section.
* <https://github.com/1337isnot1337/bsd-further/pull/871> Chose a sign so the witness sums to the absolute value of the tally. The resulting bound handles both equality and the valuation estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/872> Subtracted the tangent of the quadratic label at the target index. The remainder is a sum of weighted squared distances, which separates distinct indices.
* <https://github.com/1337isnot1337/bsd-further/pull/873> Proved the volume factor for positive dilations once and used it in the momentum and polar-coordinate integrals.
* <https://github.com/1337isnot1337/bsd-further/pull/876> Defined Weave products by multiset recursion. The swap law makes the result independent of the order of insertion.
* <https://github.com/1337isnot1337/bsd-further/pull/878> Intersected the domains of finitely many representatives and applied the gate operation there. Almost-everywhere equality makes the ultraproduct construction independent of the representatives.
* <https://github.com/1337isnot1337/bsd-further/pull/879> Proved one restriction lemma for fan stability. Corresponding packet pairs transfer the splitting test on either subinterval.
* <https://github.com/1337isnot1337/bsd-further/pull/880> Halved the attainable target rank while keeping the source increment fixed. Iteration rules out a positive gap in the diagonal kernel estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/886> Evaluated the reciprocal integral on an open interval once for both momentum shells and wedge content. The calculation along a ray needs only the inner product. OpenAI Codex and Cinna Davis restricted the dimension and measurability assumptions to the Gaussian integral.
* <https://github.com/1337isnot1337/bsd-further/pull/887> Inducted on tickets to show that the error vanishes on votes. Density extends the equality to all cuts and yields purity of the rectangle.
* <https://github.com/1337isnot1337/bsd-further/pull/889> Expressed the column toll as a supremum over marked columns. Separating the independent choices in the two soft maxima gives the tensor formula, including the empty product.
* <https://github.com/1337isnot1337/bsd-further/pull/891> Closed synchronized families under a join of two meets in every slot. Repeated inputs recover each binary operation, so one proof establishes locality for both.
* <https://github.com/1337isnot1337/bsd-further/pull/906> Integrated rank differences in the pairing formula for `joinBill`. One rank identity handles the correction and the part up to the cut, above which both differences vanish.
* <https://github.com/1337isnot1337/bsd-further/pull/907> Multiplied the four-point inequality by the positive weight and completed a square to cancel the cross term.
* <https://github.com/1337isnot1337/bsd-further/pull/908> Rounded adelic budgets by integer multiples of the local modulus, leaving the budget unchanged at places where the modulus vanishes. OpenAI Codex and Cinna Davis updated the conditional rewrite for the positive modulus.
* <https://github.com/1337isnot1337/bsd-further/pull/917> Identified the prefix of genuine records after sorting by uniqueness of an antitone tuple. Restricting the permutation to that prefix excludes the padding.
* <https://github.com/1337isnot1337/bsd-further/pull/920> Used linearity of the shifted sum and commutation of finite differences. Unit periodicity then gives the constant needed for an arbitrary step.
* <https://github.com/1337isnot1337/bsd-further/pull/921> Paired opposite probes to compute the Tango test moment exactly. Only the distinguished positive probe contributes its full squared distance.

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/825> Compared the linear program at a square and four times that square. The error is bounded by a multiple of the square root of the scale, so each column of the geometric grid telescopes.
* <https://github.com/1337isnot1337/bsd-further/pull/827> Constructed joint bits from the clopen sets of the prime spectrum of the commutative ring generated by the projections. Multiplication and complement of idempotents give the set operations.
* <https://github.com/1337isnot1337/bsd-further/pull/828> Shifted the base point back one step so the seven defect increments use the same left derivative. The step and the other parameter can then tend to their limits separately.
* <https://github.com/1337isnot1337/bsd-further/pull/829> Checked membership in the reflected cube one coordinate at a time. Only the moving coordinate needs new bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/830> Minimized the coefficient of the mixed distance term in the midpoint inequality. Moving both endpoints would improve any positive minimum.
* <https://github.com/1337isnot1337/bsd-further/pull/832> Intersected every level set with the set of integration before counting its indicators. The number of contributing layers is then a single ceiling.
* <https://github.com/1337isnot1337/bsd-further/pull/833> Took the infimum of the rational cuts in the closed interval itself. A cut that fails contributes the upper endpoint, which also handles an empty family.
* <https://github.com/1337isnot1337/bsd-further/pull/836> Included the common factor in the witness for an imposed tropical comparison. Cancellation then absorbs a factor, and both directions descend by removing powers successively.
* <https://github.com/1337isnot1337/bsd-further/pull/837> Measured increments above the lower end of a set interval. Splitting a coordinate fiber gives two smaller intervals whose costs telescope up to the submodularity defect.
* <https://github.com/1337isnot1337/bsd-further/pull/838> Kept five choices in a scale and defined the other sixteen parameters from them. Their equations hold by definition and the order estimates follow from the five initial bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/839> Expressed a rectangle supported on one slot as the image of the coordinate injection. Taking the join of these images reconstructs the constant rectangle.
* <https://github.com/1337isnot1337/bsd-further/pull/848> Restricted both maps in the pairing to their images and used the change in kernel and cokernel sizes to prove balance. The two fixed-point arguments now share a lift for powers.
* <https://github.com/1337isnot1337/bsd-further/pull/849> Fixed the upper rows of the compound determinant. Multilinearity expands just the choices of coupling or identity in the lower rows.
* <https://github.com/1337isnot1337/bsd-further/pull/850> Grouped words of square length by type. A binary split at each level incurs a linear cost, too small to accommodate a quadratic price gap.
* <https://github.com/1337isnot1337/bsd-further/pull/853> Proved the affine estimate on a compact support using a Lebesgue number. The identity map gives locality, and continuous extension gives the convergence step.
* <https://github.com/1337isnot1337/bsd-further/pull/855> Chose a common letter for the left sides of word splits. Associativity identifies products for nested splits, and intersecting the left sides handles overlapping splits.
* <https://github.com/1337isnot1337/bsd-further/pull/857> Separated the copies of one letter and inducted on the alphabet in the tensor price argument. One power estimate covers short words and remainders.
* <https://github.com/1337isnot1337/bsd-further/pull/858> Checked the two operand types before either Silk reader descends into a heterogeneous operation. Rejected operations leave no partial entries in the cache.
* <https://github.com/1337isnot1337/bsd-further/pull/860> Removed the moving-strike and dilation lemmas left over from the quantile proof. The convolution estimate uses call differences directly.
* <https://github.com/1337isnot1337/bsd-further/pull/862> Reset one coordinate to reduce carry coupling to a permutation of integer pairs. A single forward jump bounds the displacement on the active rectangle.
* <https://github.com/1337isnot1337/bsd-further/pull/865> Chose signs with zero coefficients outside the support as part of the induction. The parallelogram identity bounds the average cost of the two choices at a new point.
* <https://github.com/1337isnot1337/bsd-further/pull/867> Obtained the identity law for block mixing from idempotence and injectivity. The shear identity then follows, so neither law needs a separate field.
* <https://github.com/1337isnot1337/bsd-further/pull/868> Evaluated the absolute sum on a field of definition and compared choices in their compositum. Additivity now requires two finite summands, as the height argument does. The sum is zero outside this domain.
* <https://github.com/1337isnot1337/bsd-further/pull/869> Used the same reciprocal change of radial variable for positive and negative axial projections. Its absolute derivative gives the measure on each ray.
* <https://github.com/1337isnot1337/bsd-further/pull/874> Used the selector laws for singleton projectors to patch the local data. Multiplication by their sum tests equality in the finite case.
* <https://github.com/1337isnot1337/bsd-further/pull/875> Subtracted two decompositions of the identity after a pin split. The displayed summand cancels, identifying the transported projector onto the hidden pins.
* <https://github.com/1337isnot1337/bsd-further/pull/881> Used the complementary projections of the old and fresh anchors to compute the diagonal and cross terms in a lifted query.
* <https://github.com/1337isnot1337/bsd-further/pull/882> Permuted the samples by translating one coordinate of the product. Uniform continuity controls the approximation on the resulting finite fibers.
* <https://github.com/1337isnot1337/bsd-further/pull/883> Passed the face inequalities and convex combinations of scores at a common hub directly to the volume limit. Subtracting the same rent on both sides removes the extra bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/884> Computed the weight of a gather by splitting off one slot at a time. Starting with the empty gather covers the singleton case too.
* <https://github.com/1337isnot1337/bsd-further/pull/885> Removed the unused column-space rank formulas for horizontal stacks. The argument uses the row-space criterion and transports disjointness by adjoints.
* <https://github.com/1337isnot1337/bsd-further/pull/888> Chose height four times the product of the divisors in the small-polynomial argument. Three times that product suffices for the coefficient count, and the same height bounds the homogenized degrees.
* <https://github.com/1337isnot1337/bsd-further/pull/890> Removed the interpolation columns and jet arrays left unused after the cusp bound began using a rational shift of the Eisenstein series.
* <https://github.com/1337isnot1337/bsd-further/pull/909> Chose the paired axes and their disjoint reserves with one injection. A finite initial segment accommodates the prescribed points.
* <https://github.com/1337isnot1337/bsd-further/pull/913> Projected the resolvent equation from a compact normalized slice. Closedness puts the limiting zero pair in the projection and yields an eigenvector.
* <https://github.com/1337isnot1337/bsd-further/pull/914> Selected a cluster point ordered first by the cost bound and then by the price vector. The same point minimizes cost and supplies the comparisons for extremality.
* <https://github.com/1337isnot1337/bsd-further/pull/915> Inducted on the total slot budget in the coupling inequality. Applying the one-sided step to the reversed coupling covers the other side.
* <https://github.com/1337isnot1337/bsd-further/pull/919> Took the supremum of the tail thresholds that keep half the positive score. A cut just past the supremum leaves a positive slice of the required width.

#### Kian Stelovsky (kian1s)

* <https://github.com/1337isnot1337/bsd-further/pull/831> Moved the interpolation nodes using the shared letter on the intersection. Interpolating at zero keeps precisely the matching letters and removes the separate mask argument.
* <https://github.com/1337isnot1337/bsd-further/pull/846> Averaged Walsh characters over mixers using a binary shear that fixes the prescribed stripe. Independent sampling then gives a smaller deck that works for every nonzero frequency.

#### Kyle Reagle (kdreagle) with Claude Opus 5.6

* <https://github.com/1337isnot1337/bsd-further/pull/851> Removed unused declarations across the proof. OpenAI Codex and Cinna Davis kept the finite index instance needed to glue Cartier sections.
* <https://github.com/1337isnot1337/bsd-further/pull/852> Extended the shared induction for finite sums to products and three related quantities. Callers use these lemmas or the corresponding Mathlib results.
* <https://github.com/1337isnot1337/bsd-further/pull/854> Registered the missing continuity lemmas for `fun_prop` and used equality on a dense set to extend identities.

#### Theo7c with Claude Opus 5.6

* <https://github.com/1337isnot1337/bsd-further/pull/877> Chose links compatible with roofs and proved that the resulting functor preserves operations strictly. This removes separate normalization arguments for each operation.

#### OpenAI Codex and Cinna Davis (1337isnot1337)

* <https://github.com/1337isnot1337/bsd-further/pull/892> Enlarged the two boxes to a common radius so that both the meet and the join of the packed inputs lie in one order interval.
* <https://github.com/1337isnot1337/bsd-further/pull/893> Moved a conditional coefficient through the representation before summing. Each window action can then be read off from its single possible nonzero entry.
* <https://github.com/1337isnot1337/bsd-further/pull/894> Applied the degree distance estimate at twice the annealing step. Averaging the resulting inequalities cancels the optimizer score.
* <https://github.com/1337isnot1337/bsd-further/pull/895> Recovered monotonicity from convexity and the limit at infinity, then applied parity to obtain the other tail. Comparing the prices at zero and one gives nonnegative mass.
* <https://github.com/1337isnot1337/bsd-further/pull/896> Described the integral entries as the inverse image of the valuation ring. Its subring laws and the reduction map handle finite sums.
* <https://github.com/1337isnot1337/bsd-further/pull/897> Expressed the cross-copy shear as an identity plus a sum of matrix units. Disjoint middle indices make the square of the sum zero, giving the inverse.
* <https://github.com/1337isnot1337/bsd-further/pull/898> Applied one finger projection to a relation among rows. It recovers the corresponding summand, proving independence and additivity of rank.
* <https://github.com/1337isnot1337/bsd-further/pull/899> Used agreement of integral representatives to compare inclusion and projection graphs. The existing image and inverse-image bounds suffice for closure of neutral packs.
* <https://github.com/1337isnot1337/bsd-further/pull/900> Applied the finite product estimate to a constant family of bonds and to a family of individual menu choices. The empty product supplies the zeroth powers.
* <https://github.com/1337isnot1337/bsd-further/pull/901> Transferred triangle incidence using equality on the three wall images at the required widths. The inactive factor on the right acts by the identity.
* <https://github.com/1337isnot1337/bsd-further/pull/902> Pulled the pencil detection inequality back to the source and reflected it through an epimorphism. Naturality interchanges the two inverse images.
* <https://github.com/1337isnot1337/bsd-further/pull/903> Used uniqueness of the slice to identify the constructed and chosen packs. The same cut and endpoint calculation gives both slides.
* <https://github.com/1337isnot1337/bsd-further/pull/904> Stated the pressure slope law for finite index types in the original universe. It applies directly when one more penalty is added to a family.
* <https://github.com/1337isnot1337/bsd-further/pull/905> Compared the two rays of a tripod at a common height. Convexity and their distance at height one give the sum of the target heights without a doubling assumption.
* <https://github.com/1337isnot1337/bsd-further/pull/916> Passed a sequence of lower score bounds to the limit by upper semicontinuity. Stability at a differentiable strike supplies the Cauchy sequence of regular points.
* <https://github.com/1337isnot1337/bsd-further/pull/918> Recovered the graded projections from the inclusions and preservation of lower cuts. Testing a box on each summand determines its pullback.
* <https://github.com/1337isnot1337/bsd-further/pull/931> Separated the cut and typing assumptions for lifting components from the commutation assumption for naturality on induced arrows.
* <https://github.com/1337isnot1337/bsd-further/pull/940> Cancelled the common positive factor in the uniformity equations for two fibers. Using one reference fiber as a complementary coordinate avoids padding the alphabet.
* <https://github.com/1337isnot1337/bsd-further/pull/941> Recovered translation invariance from the scored law at zero score. Joint convexity at the midpoint and homogeneity give the placement bound.
* <https://github.com/1337isnot1337/bsd-further/pull/942> Treated the zero-cost faces as a closed convex cone and tested the wall inequalities on negatives of dual vectors. The double dual recovers the desired faces.
* <https://github.com/1337isnot1337/bsd-further/pull/943> Applied continuity of volume directly to the converging leaf widths. The pin pullback follows from its own law without the extra sky hypotheses.
* <https://github.com/1337isnot1337/bsd-further/pull/944> Applied the original split identity to a signal annihilated by the old anchors. The complementary projection fixes the signal and gives its fresh coordinates.
* <https://github.com/1337isnot1337/bsd-further/pull/945> Evaluated the diagonal tariff bound on the only possible nonzero entry in each column. This removes the nonarchimedean assumption from the comparison.
* <https://github.com/1337isnot1337/bsd-further/pull/946> Recorded nonnegativity of the integrable grid majorant and reused it for partial sums of the mean fee.
* <https://github.com/1337isnot1337/bsd-further/pull/947> Dropped the nonnegative escape term on the lower side of the energy inequality. Only the upper side needs tightness to identify its limit.
* <https://github.com/1337isnot1337/bsd-further/pull/948> Used a strict failure of safety to obtain a finite floor and a positive number of copies. Raising the bid by the error divided by that number contradicts maximality.
* <https://github.com/1337isnot1337/bsd-further/pull/949> Realized the whole market profile on the original sample space. Threshold comparison and subtraction of signals now use that same realization.
* <https://github.com/1337isnot1337/bsd-further/pull/950> Proved a common formula for the sum of a jet and a multiplication range. It handles both the scalar shift and the prime power in the colength calculation.
* <https://github.com/1337isnot1337/bsd-further/pull/951> Evaluated the endpoint chord bound at the tick chosen by calibration. The existing allowance absorbs the deviation of the polygon.
* <https://github.com/1337isnot1337/bsd-further/pull/952> Moved a finite penalty family and a test to a common later stage. Density and continuity then give spectator stability without completeness of the ambient sheet.
* <https://github.com/1337isnot1337/bsd-further/pull/955> Bounded the dimension of a supported subobject by the slice rank. Its factorization into cell mass and bounded multiplicity gives the density estimates directly.
* <https://github.com/1337isnot1337/bsd-further/pull/956> Applied one step of separation to bound the incoming error by the discounted target slack. The retreat estimate no longer needs a bound on the starting clock.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/910> Proved that thermal budgets are closed under addition, nonnegative scaling, averaging and pointwise limits. Five costs now use these closure laws.
* <https://github.com/1337isnot1337/bsd-further/pull/911> Used symmetry of polarization to derive the right-hand additive identities from the left-hand map.
* <https://github.com/1337isnot1337/bsd-further/pull/912> Shared the arrow and multiplication tests for the two injections and the two projections of a binary matrix stack.

### 270 pull requests merged through 24488374

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/922> Lifted a bounded flag one rational cut at a time. Finite meets and joins give compatible bounds, and density of the rationals determines the limit flag.
* <https://github.com/1337isnot1337/bsd-further/pull/923> Telescoped the capacity increments on one translated partition. Applying the bounds one mesh step apart squeezes the grid sum between two increments.
* <https://github.com/1337isnot1337/bsd-further/pull/926> Used induction on finite joins to show that the supremum of lifts below each point still lifts it.
* <https://github.com/1337isnot1337/bsd-further/pull/932> Evaluated a sum against a column supported at a single subset. Inserting or erasing an index gives the two exterior product formulas.
* <https://github.com/1337isnot1337/bsd-further/pull/934> Indexed the shear by its source column. Its two signed weights give the same cost difference in both center inequalities.
* <https://github.com/1337isnot1337/bsd-further/pull/937> Filtered the allowed test vectors once. Terms of nonnegative weight vanish, so both local estimates need only the remaining terms.
* <https://github.com/1337isnot1337/bsd-further/pull/938> Summed the two staircase tails as one geometric series. The residual is its last term, and the shifted sum omits a nonnegative term.
* <https://github.com/1337isnot1337/bsd-further/pull/939> Split the block tensor by the first coordinate. On its support the other two tags must agree with the first.
* <https://github.com/1337isnot1337/bsd-further/pull/980> Substituted the same feasible tree at every matching leaf. The multiplicities scale together, so monotonicity no longer needs two separate approximations.
* <https://github.com/1337isnot1337/bsd-further/pull/981> Generated the extended chart by finite pastings. Induction in each argument proves closure under joins and meets.
* <https://github.com/1337isnot1337/bsd-further/pull/982> Preserved the exact unit diagonal at every iteration. The two half corrections at a diagonal entry add up to its Gram error.
* <https://github.com/1337isnot1337/bsd-further/pull/983> Built the inverse-closed hull in finite stages. Each stage stays small under the unary and binary operations, as does their countable union.
* <https://github.com/1337isnot1337/bsd-further/pull/984> Split an ambient cut into the kernel and image of a commuting map. The overlap bound controls the sum of kernel lengths by induction.
* <https://github.com/1337isnot1337/bsd-further/pull/985> Chose finitely many coordinates that distinguish all members of the finite family. The same distinctions hold on every larger coordinate set.
* <https://github.com/1337isnot1337/bsd-further/pull/986> Mapped the splitting to the evaluation point, changed frames by units and applied the coordinate criterion there.
* <https://github.com/1337isnot1337/bsd-further/pull/987> Scaled the comparison cube by the reciprocal of the separation and counted the separating signs for each pair of rows. The resulting width bound depends linearly on the separation.
* <https://github.com/1337isnot1337/bsd-further/pull/988> Indexed the Fourier basis by shift orbits and their active frequencies. Each orbit appears once in the identity expansion.
* <https://github.com/1337isnot1337/bsd-further/pull/989> Counted the self-maps of each stage using its fresh names. Disjointness of the fresh sets lets the stage estimates add up.
* <https://github.com/1337isnot1337/bsd-further/pull/992> Evaluated both constant tails at one sufficiently large radius and extended the graph of the signed step integral as a single linear relation.
* <https://github.com/1337isnot1337/bsd-further/pull/993> Compared the two exponentials directly in the perturbation estimate. The charge budget now uses only polynomial terms.
* <https://github.com/1337isnot1337/bsd-further/pull/994> Proved one long-interval estimate for moving a port. It applies both at a shared hub and on separate rails.
* <https://github.com/1337isnot1337/bsd-further/pull/995> Intersected the initial segment with the support of the uniform distribution. The clipped distribution function gives both open and closed threshold formulas.
* <https://github.com/1337isnot1337/bsd-further/pull/996> Used the sum estimate that selects a nonzero word from each live histogram. The bound on its product replaces three fields of the tensor price laws.
* <https://github.com/1337isnot1337/bsd-further/pull/997> Identified the orbit of a topologically generated group with that of a single element when the smaller subgroup acts trivially. This gives both inertia and Frobenius periods.
* <https://github.com/1337isnot1337/bsd-further/pull/999> Deduced independence from a cover whose block lengths add to the total. Independence then computes the lengths and intersections of the direct blocks.
* <https://github.com/1337isnot1337/bsd-further/pull/1000> Applied the adjoint resolvent identity to the updated column. The same scalar rescaling gives the rank-one inverse update and the change in the border flow.
* <https://github.com/1337isnot1337/bsd-further/pull/1001> Polarized the tint projection by subtracting the squares of sums and differences over ordered pairs. The diagonal corrections cancel.
* <https://github.com/1337isnot1337/bsd-further/pull/1002> Interpolated functions on residue classes in the degree-zero part of a filtration. The slope and tail arguments use the same Witt digit separators.
* <https://github.com/1337isnot1337/bsd-further/pull/1003> Proved the discriminant bound and equality on the stable region together. Dividing the doubled estimate by four preserves an error allowance of one third of the doubling loss.
* <https://github.com/1337isnot1337/bsd-further/pull/1004> Shared the estimate for removed roots on a circle, including the case with an entire multiplier. The normalized logarithm bound halves the constant in the derivative estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1005> Proved that each level set of the inner product with a nonzero vector lies in a proper affine subspace. Absolute continuity makes these walls null in both momentum arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1006> Used the single denominator from the root bound. Reduction to jets is injective on the subgroup it clears, and the inverse extends additively.
* <https://github.com/1337isnot1337/bsd-further/pull/1009> Factored the two strip overlaps into an interval intersection and one correlation over Haar measure.
* <https://github.com/1337isnot1337/bsd-further/pull/1011> Restricted the orbit and fixed-field hypotheses to automorphisms over the given subfield of the complex numbers, then applied the existing Galois criteria.
* <https://github.com/1337isnot1337/bsd-further/pull/1012> Applied disjoint Frobenius shifts to the entire residue fiber. The place count bounds the fiber and its inertia orbit together.
* <https://github.com/1337isnot1337/bsd-further/pull/1013> Inducted on membership of a cut and its complement in the closed sublattice together. Complementation exchanges the two claims.
* <https://github.com/1337isnot1337/bsd-further/pull/1016> Constructed the modular form at the target subgroup using moderate growth and the inclusion of the principal congruence subgroup.
* <https://github.com/1337isnot1337/bsd-further/pull/1018> Used one cyclic average of matrices for both twisted conjugacy arguments. Shifting the coefficients gives the intertwining equation.
* <https://github.com/1337isnot1337/bsd-further/pull/1019> Extended the price on finite sets of sites and pulled it back by a retraction. Each object has fixed finite support, so agreement there passes to the limit.
* <https://github.com/1337isnot1337/bsd-further/pull/1020> Used the criterion for strict positivity on the kernel both to supply the padding gap and to compare nested cost row spaces.
* <https://github.com/1337isnot1337/bsd-further/pull/1021> Checked the translated separator bounds at a point of the patch core and a point of positive value in the outer sector.
* <https://github.com/1337isnot1337/bsd-further/pull/1022> Used the two slope equations of the standard short Weierstrass model for both chords and tangents in projective addition.
* <https://github.com/1337isnot1337/bsd-further/pull/1023> Expanded a periodic coefficient filter in additive characters. Each character translates a form by a rational number, which gives one argument for both weights.
* <https://github.com/1337isnot1337/bsd-further/pull/1024> Integrated the positive exponential series for the Bose kernel term by term. The integrals form a convergent sum of reciprocal squares.
* <https://github.com/1337isnot1337/bsd-further/pull/1029> Read each monomial coefficient by induction on the vanishing order. The leading jet is one, so the general triangular system is unnecessary.
* <https://github.com/1337isnot1337/bsd-further/pull/1032> Bounded the square of the base-p digit sum by induction on the quotient. Legendre’s formula transfers the bound to the valuation defect.
* <https://github.com/1337isnot1337/bsd-further/pull/1034> Subtracted the square of the pivot row to isolate a unit pivot. The residual vanishes on the pivot column and preserves the other zero columns.
* <https://github.com/1337isnot1337/bsd-further/pull/1035> Transferred completeness along the isometry onto the closed image of the base field, then applied finite-dimensional completeness.
* <https://github.com/1337isnot1337/bsd-further/pull/1036> Used a single connecting map for the cyclic defect estimate and the clasp argument. Two lifts of a defect differ by a sweep.
* <https://github.com/1337isnot1337/bsd-further/pull/1037> Contracted towards a fixed point and rescaled the width once. The same geodesic family gives the exact formula on flats and the midpoint comparison.
* <https://github.com/1337isnot1337/bsd-further/pull/1038> Normalized a power series root by extracting the initial factor and a constant. The remaining series has constant coefficient one, so the two calculations use the same jet and integrality argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1039> Trimmed the sum of the common parts of the divisors along listed edges. Averaging bounds the lost degree by the number of conflicts.
* <https://github.com/1337isnot1337/bsd-further/pull/1040> Lifted the three points for the group laws and the line test in succession, starting with the integer ring.
* <https://github.com/1337isnot1337/bsd-further/pull/1041> Defined column masking by taking adjoints before and after row masking. The support and linearity laws follow from the row formulas.
* <https://github.com/1337isnot1337/bsd-further/pull/1042> Counted modes at their odd energies. Adjacent even energies give a telescoping bound on the exponential weights.
* <https://github.com/1337isnot1337/bsd-further/pull/1043> Read the grid component formulas from the edge rules of the common constructor.
* <https://github.com/1337isnot1337/bsd-further/pull/1044> Reduced the size of the first rectangle graph in the greedy matching. The smaller graph still contracts enough to pay for the recursive step.
* <https://github.com/1337isnot1337/bsd-further/pull/1045> Used the error allowance for the threshold tests to sharpen the cut bound. The number of mixing digits per radix level fell from 128 to 32.
* <https://github.com/1337isnot1337/bsd-further/pull/1046> Counted the doublings needed for the volume, reciprocal gate and numerical factor directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1047> Indexed the bounded-moment relation by the original family. Addition and multiplication preserve its source and link exactly.
* <https://github.com/1337isnot1337/bsd-further/pull/1048> Applied independence of distinct multiplicative characters on the smaller ring to obtain integral trace generators in arbitrary characteristic.
* <https://github.com/1337isnot1337/bsd-further/pull/1049> Expressed the large chart as a directed union of fields of positive width. Each generator lies at one of these levels.
* <https://github.com/1337isnot1337/bsd-further/pull/1050> Controlled all six coordinate perturbations by the cube root of the sum of their absolute cubes. Its cube is exactly the error in the estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1051> Checked field membership by pulling back along evaluation and used the residue bounds directly in the sample cotangent criterion.
* <https://github.com/1337isnot1337/bsd-further/pull/1052> Extended wave observables to packets by composing the additive maps for mapping and summing a multiset.
* <https://github.com/1337isnot1337/bsd-further/pull/1053> Counted knot indices by clipping the integer interval to the allowed range before passing to finite indices. The sharper count reduces the translation grid.
* <https://github.com/1337isnot1337/bsd-further/pull/1054> Used the four-factor interchange and dependent product equivalences for register wiring. The controlled map keeps the first input fixed.
* <https://github.com/1337isnot1337/bsd-further/pull/1055> Removed a decoding bundle, its projection instance and the cell identification class after checking that the remaining proofs no longer use them.
* <https://github.com/1337isnot1337/bsd-further/pull/1056> Generated the projection formulas from the stack and sum arrows. Additivity of the lifts gives diagonal additivity.
* <https://github.com/1337isnot1337/bsd-further/pull/1057> Compared the four coordinates of the two quaternion products. The last two coordinates give the criterion for commuting with the imaginary unit.
* <https://github.com/1337isnot1337/bsd-further/pull/1058> Averaged the weighted group elements inside the closed subspace of their finite sums. The covariance operator gives the desired vector there.
* <https://github.com/1337isnot1337/bsd-further/pull/1059> Used one induction on successive half-space cuts to describe both Dusk plans and virtual paths.
* <https://github.com/1337isnot1337/bsd-further/pull/1061> Binned the first two splits at their actual logarithmic bound. The compactness cutoff then determines the size of the selector board.
* <https://github.com/1337isnot1337/bsd-further/pull/1062> Used polynomial approximation to show that vanishing moments force the signed integral of every continuous test on the unit interval to vanish.
* <https://github.com/1337isnot1337/bsd-further/pull/1064> Counted the centers in the half-open logarithmic interval by rounding up at both endpoints. This includes the left endpoint and excludes the right.
* <https://github.com/1337isnot1337/bsd-further/pull/1066> Deduced inverse relabeling from the composition law and the inverse law for layouts. The underlying equivalence formulas are generated from the constructors.
* <https://github.com/1337isnot1337/bsd-further/pull/1067> Combined the two middle switches on the same pairs in the Beneš factorization. This saves one toggle layer for every positive depth.
* <https://github.com/1337isnot1337/bsd-further/pull/1068> Bounded the number of labels using the rounded knot counts and at most twelve axes. The required exponent for the column supply drops from 200 to 64.
* <https://github.com/1337isnot1337/bsd-further/pull/1069> Started the greedy approximation at an arbitrary passing cut. The one-sided gap tends to zero, which puts the limit above the starting cut and gives maximality.
* <https://github.com/1337isnot1337/bsd-further/pull/1073> Counted mesh hops by the number of symbols that differ. Covering only those positions gives a smoothing parameter linear in the number of blocks.
* <https://github.com/1337isnot1337/bsd-further/pull/1108> Derived the width comparison from the original link. The finite comparison uses its coupling and projection estimates, and the limiting argument takes its focusing sequence from the same link.
* <https://github.com/1337isnot1337/bsd-further/pull/1109> Used reindexing for the one-letter and split filtrations. Chainability orders the words directly and the mass formula now follows from the tensor product of cells.
* <https://github.com/1337isnot1337/bsd-further/pull/1110> Proved that restricting a matrix along two embeddings preserves finite support. The four block projections now use this linear map and the standard rules for linear operations.
* <https://github.com/1337isnot1337/bsd-further/pull/1122> Used the ordered field embedding for exact expressions and the standard-part laws for approximations. Division and inversion still require an exact divisor. The tactic checks each hint and rewrites with the embedding laws.
* <https://github.com/1337isnot1337/bsd-further/pull/1135> Used right limits of the supporting slopes for the tail masses. Integrating the triangular payoff kernel in either order gives the second moment. Both arguments credit OpenAI Math result 387.
* <https://github.com/1337isnot1337/bsd-further/pull/1145> Adapted Andrew Sutherland’s finite shifts in <https://github.com/AndrewVSutherland2/FLTspeedrun/blob/4842a3df82d51280e5efe538aba66ef1d8ef3d8a/proof/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Extract.lean#L97-L194> to the orbit cone. Compactness turns near equality on finite sums into a common eigenvector.
* <https://github.com/1337isnot1337/bsd-further/pull/1157> Applied wire comparison to the distances realized over one field with a fixed absolute value. Compactness gives closedness, and pulling back after insertion gives the new point. This removes the need for a scaling assumption on the family.
* <https://github.com/1337isnot1337/bsd-further/pull/1177> Induction on the fit proves compatibility for diagonal packs. Extending the fitted data along the certificate injection lets flattening use arbitrary ultrafilters. Witness recovery still needs freeness. Direct slide and seed arguments replace the remaining service records.
* <https://github.com/1337isnot1337/bsd-further/pull/1186> Mapping scalar entries into endomorphisms makes the operator product theorem apply to scalar matrices. Projections, columns, diagonal matrices and the identity use the same specialization.
* <https://github.com/1337isnot1337/bsd-further/pull/1192> The host rank bound controls both the middle object and the quotient. Choosing their links together gives the required source by definition. The existing middle witness handles a change of target.
* <https://github.com/1337isnot1337/bsd-further/pull/1197> Defined the diagonal and the coordinate injections as tuples. Telescoping the dimension of the image shows that two partial sums with the same start and increments act identically on the given zone.
* <https://github.com/1337isnot1337/bsd-further/pull/1200> Derived the leak and relay identities from the common context calculation. An integral embedding has factor one. A cylinder uses the limiting length of the complement. The closure inequality gives fusion before conversion to a relay.
* <https://github.com/1337isnot1337/bsd-further/pull/1201> The kernel and the canonical tape of the same width give two limits for the same normalized deficit. Uniqueness gives their common price. The two-tape identity supplies the diagonal length directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1204> Represented both the price of a triangle and the trace of piecewise linear functions by measures using the Bose representation lemma. A tent or a segment supplies a positive test at each point.
* <https://github.com/1337isnot1337/bsd-further/pull/1209> Compared the clamped pressures at each sample using an optimizer at that sample. Averaging the inequalities needs no integrability result for a selected optimizer.
* <https://github.com/1337isnot1337/bsd-further/pull/1214> Compared two empty pressures by adding the other matrix as an independent block and swapping the blocks. A common unpinned block then gives the crossing identity without calculating the rank of a session.
* <https://github.com/1337isnot1337/bsd-further/pull/1215> Built the mesh functional from bounded tests. The positive standard mass lets the proof rescale a mean and removes the extra separation argument for the cone.

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/924> Subtracted the proposed linear growth from the cost along an integer ray. Convexity and an upper bound force the first difference to be nonpositive.
* <https://github.com/1337isnot1337/bsd-further/pull/925> Compared the theta sums at radii one and two. The resulting bound at radius one pays for each Gaussian term in the monotonicity argument.
* <https://github.com/1337isnot1337/bsd-further/pull/927> Bounded the residual rank by counting generators of the row span. The matrix power and bin distance arguments use the support of each row.
* <https://github.com/1337isnot1337/bsd-further/pull/933> Assigned the extra width to zero scores in the subadditivity bound for the soft maximum. Both shear inverse arguments now use the same cut of the off-diagonal part.
* <https://github.com/1337isnot1337/bsd-further/pull/935> Bounded the distance between knot centers from two quotient and remainder decompositions of the same index. Row labels now determine the slopes.
* <https://github.com/1337isnot1337/bsd-further/pull/998> Tracked the kernel of the first section under the second. Commutation carries a positive deficit to the next image, where descent rules it out. OpenAI Codex and Cinna Davis adapted the stable image proof to the new step lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/1007> Used one positive-part bound for integrability, cutoff and convergence of the lamp excess. Integrability on pairs also gives the directed estimate. OpenAI Codex and Cinna Davis updated the names of the conditional rewrite lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/1008> Applied the hull map bound in each tensor variable to obtain submultiplicativity. The wire price calculation now uses the shared labels.
* <https://github.com/1337isnot1337/bsd-further/pull/1010> Compared adjacent slopes along integer rays and took a rational limit from above for the mixed determinant bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1015> Expanded the residual of a contraction product directly into two residuals and a product of first-order terms. The same identity applies to tensor products and lifts.
* <https://github.com/1337isnot1337/bsd-further/pull/1017> Defined meet and join by the domain and codomain of the generic identity. Their universal properties give the order laws, and the meet proves symmetry of commensurability. OpenAI Codex and Cinna Davis made the lattice operations available in the flag proofs and unfolded them in the integrality argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1025> Derived the cost of adding one point from the increment and wire bounds, then applied it directly in the sweep.
* <https://github.com/1337isnot1337/bsd-further/pull/1026> Defined the comparison in the horizon order. Addition with a shared state combines finite price bounds before passing to the eventual inequality.
* <https://github.com/1337isnot1337/bsd-further/pull/1027> Proved the scale estimate with exponent one and used the standard extremum lemmas with the arguments ordered to preserve the tie rule.
* <https://github.com/1337isnot1337/bsd-further/pull/1028> Differentiated the Lambert recurrences before clearing factors. Avoidance of the lattice supplies both domain conditions for the torsion coordinates.
* <https://github.com/1337isnot1337/bsd-further/pull/1030> Applied one Noetherian selection lemma to both the maximal absolute value and the maximal unit locus.
* <https://github.com/1337isnot1337/bsd-further/pull/1031> Recovered each selector block by right multiplication with its cell. The independent cell images give the rank of their sum.
* <https://github.com/1337isnot1337/bsd-further/pull/1033> Encoded the full mark space in the rank obstruction. The leak inequality cancels the blue dimension in the diagonal bound. OpenAI Codex and Cinna Davis updated the names of the conditional rewrite lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/1074> Estimated each marked displacement relative to the starting tag. The two error bounds give both travel limits at once, and setting one travel to zero gives the one-step lock.
* <https://github.com/1337isnot1337/bsd-further/pull/1075> Cancelled the common horizontal scale before taking the limit. The resulting surplus ratio controls both payment and packing, and a direct choice of the site count bounds each share.
* <https://github.com/1337isnot1337/bsd-further/pull/1077> Bounded the change in radius on the leg that stays on one ray. The other leg goes through the origin, giving the triangle inequality. Reflection puts both points on a common line. OpenAI Codex and Cinna Davis updated the conditional rewrite in the proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1078> Shifted one coefficient in the character sum. A nonzero sum then forces the frequency to annihilate each row. Jordan’s inequality bounds the chord in the kernel estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1079> Recovered all Teichmüller ghost norms from index zero by periodicity. Equality of ultrametric balls compares depths, and a single induction lifts cancellation to every power of a regular element.
* <https://github.com/1337isnot1337/bsd-further/pull/1080> Bounded the penalty by the difference between free and restricted pressure. This forces the violation to vanish and gives both optimizer limits by monotone convergence.
* <https://github.com/1337isnot1337/bsd-further/pull/1081> Used the opposite monotonicity of the root and outgoing mass increments to bound the optimizer between two uniform shifts. This gives the initial band and the probe estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1082> Parametrized the boundary data on the unit circle. One angular average now handles the analytic dependence on the second variable.
* <https://github.com/1337isnot1337/bsd-further/pull/1083> Derived sign negation by exchanging two entries in a row. The solver and its proof now use the same operations to select signs and allowed cases.
* <https://github.com/1337isnot1337/bsd-further/pull/1084> Derived linearity from concavity along lines and the midpoint identity for opposite labels. Both pairing and tilt use this criterion.
* <https://github.com/1337isnot1337/bsd-further/pull/1085> Expressed the allowed error as a multiple of the remaining gap. The fallback selection and the residue estimate use the same additive inequality. OpenAI Codex and Cinna Davis updated the membership lemma in the argument for a bounded set of scores.
* <https://github.com/1337isnot1337/bsd-further/pull/1086> Used the scaling law for moment generating functions and linearity of the inclusion of random variables into functions. A finite projection now reads its coefficients directly from the coordinate vectors. OpenAI Codex and Cinna Davis kept the finite sum argument without restoring a redundant extensionality lemma.
* <https://github.com/1337isnot1337/bsd-further/pull/1087> Proved subadditivity of the cost of two dry tests by stitching them with zero starts. Applied the finite sum inequality to recover the scan entropy bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1088> Identified the Frobenius norm with the Euclidean norm of the row norms. The coordinate bound and two applications of the vector estimate give the row and matrix bounds. OpenAI Codex and Cinna Davis retained the public metric import so the square trace identity is visible in the proof of the Gram matrix decomposition.
* <https://github.com/1337isnot1337/bsd-further/pull/1089> Collected the sets that preserve thickness into a filter. The contact limit gives a cluster point, so one refining ultrafilter realizes the requested increment and all second differences vanish.
* <https://github.com/1337isnot1337/bsd-further/pull/1090> Reindexed each row by an XOR shift and exchanged the averages. The two terms of the mean bill agree, which removes the volume calculation.
* <https://github.com/1337isnot1337/bsd-further/pull/1091> Bounded the cross term in the joint comparison inequality to obtain the distance between chords. The common endpoint estimate follows by taking both initial points equal.
* <https://github.com/1337isnot1337/bsd-further/pull/1092> Separated the inequalities in a polyhedral sweep by the sign of the coefficient. The resulting finite lower and upper bounds admit a solution exactly when each lower bound is at most each upper bound. OpenAI Codex and Cinna Davis updated the membership lemma in the description of the constraints.
* <https://github.com/1337isnot1337/bsd-further/pull/1093> Applied the greatest lower bound of the sum of two sets of admissible prices to matrix sums and products. Addition still costs one extra unit.
* <https://github.com/1337isnot1337/bsd-further/pull/1094> Proved that summing out a finite output index preserves a tensor restriction. Composition keeps the middle index until contraction, and weighted pullback uses the graph of the local map.
* <https://github.com/1337isnot1337/bsd-further/pull/1095> Extended sums by zero outside the route. After discarding assignments with zero determinant, the priority bound selects the diagonal assignment and the identity permutation in one sum.
* <https://github.com/1337isnot1337/bsd-further/pull/1096> Used monotonicity of the moment generating function and one change of variables for convolution and scaling. On either tail the clipping error equals the excess of the absolute value over the threshold.
* <https://github.com/1337isnot1337/bsd-further/pull/1097> Chose all but the last theta factor with the same label. Dividing the section and the interpolation residual at each zero gives the pencil decomposition by induction. OpenAI Codex and Cinna Davis retained the fixed degree and label differences when reconciling this induction with the proof from <https://github.com/1337isnot1337/bsd-further/pull/870>. The nonzero instance is local to the positive-degree case.
* <https://github.com/1337isnot1337/bsd-further/pull/1098> Multiplied the reversed monic relations for the page inverses. The resulting polynomial has constant term one and vanishes on the sample, so its action fixes the vector and kills it. OpenAI Codex and Cinna Davis made the local inverse instance an ordinary binding in the proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1099> Reused block diagonal powers for repeated actions. Writing the graph as the range of a pairing map lets one kernel identity handle restrictions and bijective changes of coordinates.
* <https://github.com/1337isnot1337/bsd-further/pull/1100> Composed additive maps to encode box coordinates. Operator norm estimates bound the embedding in both directions, and inclusion of intervals gives the bounds for balanced representatives.
* <https://github.com/1337isnot1337/bsd-further/pull/1101> Cancelled both common factors before the induction on the two witness exponents. Each term of the join now uses one fewer factor from one witness. OpenAI Codex and Cinna Davis kept the common catalyst from <https://github.com/1337isnot1337/bsd-further/pull/836> and used the new proof after cancelling it on each side.
* <https://github.com/1337isnot1337/bsd-further/pull/1102> Certified a polynomial difference by adding the subtrahend back. The same check and the cached equality show that an alias has zero difference.
* <https://github.com/1337isnot1337/bsd-further/pull/1103> Used uniqueness of quotient and remainder to match the packed digits and tails. A balanced monomial is a quotient of a product by itself, so its absolute value is at most one even when the product vanishes.
* <https://github.com/1337isnot1337/bsd-further/pull/1104> Used measurability up to the rejection tick to identify the shifted rejection probabilities. Taking zero as the first predecessor gives one Chernoff bound for every tick. OpenAI Codex and Cinna Davis removed an unused simplification rule from the shifted walk proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1105> Applied rank-nullity on the preimage of a flag term and summed the drops in length. A positive joint kernel would use more than the initial length after finitely many steps.
* <https://github.com/1337isnot1337/bsd-further/pull/1106> Assigned each product below the cutoff one cluster coefficient and sent higher degrees to zero. Induction on the hull preserves the approximation and coefficient bounds together.
* <https://github.com/1337isnot1337/bsd-further/pull/1107> Chose a sign from the total and compared the signed function with the other summand at one support point. Subtracting zero gives the original absolute bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1111> Applied the limit for a normalized floor. A positive span makes the floor large enough that subtracting the fixed page allowance agrees with subtraction in the reals.
* <https://github.com/1337isnot1337/bsd-further/pull/1112> Chose a minimal denominator after cancelling a common factor. The resulting relatively prime numerator and denominator serve both the prime power divisibility proof and the local ring argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1113> Compared the loss of rank beyond the growing wall with the corresponding loss for the opposite wall. The area bound then gives half the rank. The two incidence arguments now share the join calculation for distinct indices.
* <https://github.com/1337isnot1337/bsd-further/pull/1114> Expanded the squared size of the same sum in the two orders given by interchange. Dividing the difference by two gives the pairing formula, and the distance calculation uses the same expansion.
* <https://github.com/1337isnot1337/bsd-further/pull/1115> Bounded the gap from a passing cut to any test by the price of that test. This bound persists at the directed supremum of passing cuts, where approximation gives a limit at zero price.
* <https://github.com/1337isnot1337/bsd-further/pull/1116> Determined the velocity law on a finite strip by extending the characteristic function from a dense orbit of rotations. Restriction to smaller strips gives the joint law on rectangles, while a one-step shift supplies a positive index for the gap estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1117> Reversed the word of binary choices and inverted each gate. The resulting program restores every initial scratch state in the same number of steps, so the lookup mask only needs a forward program.
* <https://github.com/1337isnot1337/bsd-further/pull/1118> Combined the sign and growth estimates for a bounded coefficient. The rank solver now returns disjoint layers of tied scales. The logarithm solver releases each temporary bound on its layer and carries the cost to the next one.
* <https://github.com/1337isnot1337/bsd-further/pull/1119> Applied quadrature to the negative of the integrand. The mesh bound times the drop of the function controls the error, and shrinking the mesh proves the right endpoint estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1120> Used the modular law to characterize an unchanged preimage by an intersection in the codomain. Swapping the two images gives kernel excision in the opposite seed and hence weak pullbacks.
* <https://github.com/1337isnot1337/bsd-further/pull/1121> Proved that the product omitting one branch survives evaluation at that branch. This separates the branches at each shift and forces every automorphism fixing the marker to be the identity, removing the primitive approximation hypothesis.
* <https://github.com/1337isnot1337/bsd-further/pull/1123> Expanded an element in its base-changed basis and used only its finitely supported coordinates to prove divisibility. The basis itself can be infinite.
* <https://github.com/1337isnot1337/bsd-further/pull/1124> Bounded an effective divisor by the principal divisor of its size. In the resulting finite intervals, fixed-size sets are finite and a minimal admissible modulus is primitive. The degree estimate follows from the ramification identity.
* <https://github.com/1337isnot1337/bsd-further/pull/1125> Bounded both inputs to each addition by the total magnitude of the summands, giving one induction for natural and integer sums. Signed multiplication uses one magnitude product and places it according to the two signs. OpenAI Codex and Cinna Davis updated the name of the lemma for casting a natural number into the integers.
* <https://github.com/1337isnot1337/bsd-further/pull/1126> Split a power of a sum of spans into the terms with a factor from the first span and the pure power of the second. This gives the bounded sections and the reduction step in the Rees argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1127> Chose the denominator of the code rate to be a multiple of the selector count. The grid then contains its reciprocal. The greatest valid point gives the lower bound and failure at the next point gives a near minimizer. OpenAI Codex and Cinna Davis used the current membership lemma in the code grid proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1128> Used the excess of absolute velocity over the threshold to bound the signed residual. A single margin estimate now proves both the slope and the separation of batches.
* <https://github.com/1337isnot1337/bsd-further/pull/1129> Constructed a bounded row that evaluates to one on every vector with a given pivot. The rows and pivot columns pair to a triangular matrix with unit diagonal, yielding the opposite determinant bound for the total score.
* <https://github.com/1337isnot1337/bsd-further/pull/1130> Tested column containment on the kernel of the adjoint. The two terms for a vertical stack lie in disjoint column spaces and must vanish separately.
* <https://github.com/1337isnot1337/bsd-further/pull/1131> Propagated row bounds through powers and scaled the error estimate by an exponential. The adjoint of the orthonormal columns gives the second factor in the rank decomposition.
* <https://github.com/1337isnot1337/bsd-further/pull/1132> Cancelled each parameter power in the intersection that defines the socle. The same index formula for the range of a map handles the individual factors and their product.
* <https://github.com/1337isnot1337/bsd-further/pull/1133> Transported the Teichmüller lift through the Witt vector equivalence. The constant coefficient map is reduction modulo the prime, so the lift is a multiplicative section.
* <https://github.com/1337isnot1337/bsd-further/pull/1134> Shared the sequence cover on the testable mesh and used the reward's upper bound in the uniform box proof. OpenAI Codex and Cinna Davis made the passage from a legal family to a global family explicit before applying the reward bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1136> Recorded zero time in every extra mode before rounding. Only the two original terms in the Gram sum contribute to the second moment.
* <https://github.com/1337isnot1337/bsd-further/pull/1137> Divided each admissible multiple by the section. High-code interpolation cancels the section even at its zeros and shows that the quotients come from one function.
* <https://github.com/1337isnot1337/bsd-further/pull/1138> Applied the simultaneous generalized eigenspace decomposition on the invariant subspace. The trimming condition turns each generalized eigenvector into an ordinary one. Compactness reduces the zero tests to a finite family.
* <https://github.com/1337isnot1337/bsd-further/pull/1139> Used the periods of the score gap to prove the cube and twist laws for its even part. One polarization identity now gives the cross terms in both channels.
* <https://github.com/1337isnot1337/bsd-further/pull/1140> Compared subgroup indices to identify the norm image with the fixed subgroup. Natural assignments commute pointwise, and folding the twisted relation gives ordinary conjugacy. OpenAI Codex and Cinna Davis bound the commutative group instance locally inside the proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1141> Reindexed the norm product and the cocycle sum by the same representatives of the tame quotient. The induction lemmas for inertia and the local group give the remaining closures. OpenAI Codex and Cinna Davis kept the nonzero instances local to the ring and counting arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1142> Selected a summand with the sign of the sum and at least half its magnitude. Swapping the summands handles the other selector sign after separating zero.
* <https://github.com/1337isnot1337/bsd-further/pull/1143> Took the last occurrence of each nonbottom cut. Left continuity preserves the cut there. The union of these thresholds gives one grid for the family, with zero added to cover the empty family.
* <https://github.com/1337isnot1337/bsd-further/pull/1144> Chose one factor per image value. Closure under products preserves the condition at each value when clearing poles or constructing a peak. Weak approximation now uses the distinct cut balls. OpenAI Codex and Cinna Davis used ordinary local instances in the two finite fiber proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/1146> Bounded the error in a right endpoint sum by the first rectangle. The simplex grid estimate uses the cube moment and the smoothing limit uses the integral of the exponential.
* <https://github.com/1337isnot1337/bsd-further/pull/1147> Characterized free endpoints by the absence of an earlier selected edge. After peeling, each source chooses the least index that was private in an active round. Privacy in the earlier round gives uniqueness at the target. OpenAI Codex and Cinna Davis used the current lemma for simplifying a conditional with a false hypothesis.
* <https://github.com/1337isnot1337/bsd-further/pull/1148> Shared the congruence for raising to the prime power between the Teichmüller contraction and digit separation. Two factors of the difference supply the extra prime factor, including the first digit.
* <https://github.com/1337isnot1337/bsd-further/pull/1149> Derived the empty cut identity and separation from the origin from the existing cut and disjointness laws. The induction now uses the two disjoint sides of the same fence.
* <https://github.com/1337isnot1337/bsd-further/pull/1150> Iterated the hard step up to the integer part of half the target scale. Bounding every polynomial charge by the endpoint gives the accumulated error without the auxiliary potential.
* <https://github.com/1337isnot1337/bsd-further/pull/1151> Replaced the special composition attribute with transitivity. Before searching for an inclusion, the tactic now checks that it can use that inclusion with the known relation. The cut instance applies the inclusion to the membership proof. OpenAI Codex and Cinna Davis fixed a use of this rule in the correction proof. The middle cut now comes from the goal relation, even when a local hypothesis displays membership in its underlying set.
* <https://github.com/1337isnot1337/bsd-further/pull/1152> Used the inverse frame to express jet row membership by coordinate support. A common calculation shows that the mask fixes inactive coordinates, so the remaining product runs only over active axes. OpenAI Codex and Cinna Davis used the current conditional lemmas in the masked products.
* <https://github.com/1337isnot1337/bsd-further/pull/1153> Used the Hecke neighbor cover for the Iwahori step. Mutual divisibility handles a shift below the last level, and invariance under units reduces every nonzero upper digit to the value at 1/q.
* <https://github.com/1337isnot1337/bsd-further/pull/1154> Applied rank-nullity to the positive pullback in the ribbon. Incidence and preservation of length bound the image in the other direction. Equality gives the kernel containment and the common central relation.
* <https://github.com/1337isnot1337/bsd-further/pull/1155> Read the k coordinate by evaluating the j trace after multiplying by i. Combining all four trace equations gives twice x times k. Another multiplication by k recovers x since k squared is minus one. OpenAI Codex and Cinna Davis removed unused simplifier arguments in the reconstruction proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1156> Kept the point and its segment parameter fixed and halved both subsegments. Applying the midpoint bounds to the shorter segment halves the comparison error. The midpoint estimate follows by continuous induction.
* <https://github.com/1337isnot1337/bsd-further/pull/1158> Defined the upper endpoint by the bounded meet over the original indices. The meet identities now give validity and preservation by maps. Extracting an image gives the remaining tokens when peeling a bag.
* <https://github.com/1337isnot1337/bsd-further/pull/1159> Bounded the gap to a pack by the rank gaps to its rectangles, then cancelled the colength of the pack. A floor estimate controls the surplus in the single-cone rank argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1160> Reconstructed a Kummer triple from one column of its symmetric matrix, chosen using a unit on the diagonal. Over a field the chord calculation now gives both the addition relation and the vanishing determinant.
* <https://github.com/1337isnot1337/bsd-further/pull/1161> Used direct lower-limit bounds for the complement inequality and finite-measure extensionality for uniqueness. For convergence of integrals a bounded rational approximation gives a pointwise error controlled by the second moment.
* <https://github.com/1337isnot1337/bsd-further/pull/1162> Used the common kernel and image length formula in both dimension and cut arguments. The restricted meet over selected indices telescopes the slack, and the interval bounds alone give the wrapping identity.
* <https://github.com/1337isnot1337/bsd-further/pull/1163> Checked every stamp against the depth bound before each transition. The zones and the recursive step use the same checked table, so the next stamp has the required bound without a separate induction.
* <https://github.com/1337isnot1337/bsd-further/pull/1164> Compared two epimorphisms by factoring through their common kernel. Cancelling the generic epimorphism and comparing roofs identifies the factor with the identity. Vanishing on a torsion target gives the projection formula directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1165> Checked the reduction map at both negative and ordered indices. The incoming map carries the shifted power to the desired power. For bundles its monicity identifies the two kernels and gives monicity on the quotient.
* <https://github.com/1337isnot1337/bsd-further/pull/1166> Checked the zero-height and endpoint cases in the half-open rectangles. The complementary band fixes the prefix mass, and null vertical boundaries give the almost-everywhere identities for subboxes.
* <https://github.com/1337isnot1337/bsd-further/pull/1167> Curried the section itself to pack a family of functions, using transport along the index equality. Taking sections also proves that pointwise equality defines a predicate. The binary operation now follows from the internal two-variable map. No other module used the removed existence lemma.
* <https://github.com/1337isnot1337/bsd-further/pull/1168> Derived weighted pullback with summation and transitivity from one contraction identity. The equality kernel selects a single input, and a permutation pairs the inputs and outputs of the tensor product. OpenAI Codex and Cinna Davis kept the finite contraction theorem from <https://github.com/1337isnot1337/bsd-further/pull/1094> by taking the local identity map and constant weight one in the new formula.
* <https://github.com/1337isnot1337/bsd-further/pull/1169> The unit bounds each lower slope after taking a common power. Monotonicity follows by inclusion, and the fixed-width interval for multiples forces additivity. The normalized price and both constraints follow from the same supremum construction.
* <https://github.com/1337isnot1337/bsd-further/pull/1170> Centered the unit circle at the second argument. The geometric series now converges in the sup norm there and its pointwise sum identifies the Cauchy kernel. The limit of the finite products still uses the same locally uniform convergence argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1171> Added steps to each color with a cap. Any color pending after two advances was pending after the first, which preserves its glyph. Restricting to one color recovers both push laws. OpenAI Codex and Cinna Davis used the current name of the conditional lemma for a push at a different color.
* <https://github.com/1337isnot1337/bsd-further/pull/1172> The base p raised to the reciprocal ramification index puts the absolute value of p at 1/p. Raising this base to the local degree recovers the residue field norm, so Mathlib supplies the absolute value laws even at zero.
* <https://github.com/1337isnot1337/bsd-further/pull/1173> A canonical change of the source line cancels against the correction in pullback. Applied in both directions, this leaves the ordinary translation law. The pullback composition proof uses the same identity.
* <https://github.com/1337isnot1337/bsd-further/pull/1174> Recurrence in each finite orbit supplies a periodic remainder. A cut fixes the localized sum and removes one periodic summand at a time. The two submodules are complementary, so the standard projection applies.
* <https://github.com/1337isnot1337/bsd-further/pull/1175> Induction on the images of the summands proves the box laws for pullback, splitting and regularity. Compatibility with the reindexed inclusions determines compatibility with the projections, so the column data now carry one condition in place of two.
* <https://github.com/1337isnot1337/bsd-further/pull/1176> Integer recursion builds the sequence in both directions from its value at zero. The root equation handles every negative index. Periodicity bounds the original sequence, and every positive iterate of delta vanishes.
* <https://github.com/1337isnot1337/bsd-further/pull/1178> A bounded logarithmic weight on the zero line quadruples under doubling. Its supremum is therefore nonpositive. Applying this to both differences gives uniqueness, and the frame calculation uses bounds on the product directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1179> The energy drop is the sum of the weighted variances of the test averages. When it vanishes, positive mass forces equality of the normalized averages. Continuity from the left keeps the atom at the endpoint in each closed tail.
* <https://github.com/1337isnot1337/bsd-further/pull/1180> Pulling a valuation ring back from the residue field gives a smaller valuation ring if a residue fails to be integral. Minimality rules this out.
* <https://github.com/1337isnot1337/bsd-further/pull/1181> Taking partial suprema inside the subtype of admissible profiles preserves admissibility. A countable open cover recovers the strict hypograph. Dividing by the first corner puts each rectangle inequality in relative coordinates. OpenAI Codex and Cinna Davis used ordinary local declarations for the nonempty type and its semilattice structure.
* <https://github.com/1337isnot1337/bsd-further/pull/1182> Continuity at zero removes the singularity of the shifted function. Translating its Taylor series back gives one Laurent expansion argument for both the growth and inverse constructions.
* <https://github.com/1337isnot1337/bsd-further/pull/1183> A multiple congruent to one modulo the prime gives the valuation bound by the unequal-summand law. Induction on the digit list bounds the squared digit sum before reconstructing the integer.
* <https://github.com/1337isnot1337/bsd-further/pull/1184> Apart frames give commuting cuts, so the distinguished factor can go first. Applying the left packet law once then leaves a tensor product of full cuts. OpenAI Codex and Cinna Davis reconciled the factorization with the removal of BackAPI and updated two deprecated conditional rewrites.
* <https://github.com/1337isnot1337/bsd-further/pull/1185> Injectivity of the layout constructor reduces extensionality to equality of relations. An equivalence transports the gluing witness directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1187> A series at an increment represents the function at the translated point. Its terms tend to zero at every smaller radius, which gives the bound on the radius of convergence.
* <https://github.com/1337isnot1337/bsd-further/pull/1188> Restricting equal places gives equal absolute values on the field, which suffices for Green function descent. The slack uses only the prime below the place. The chord identity uses its defining lifts.
* <https://github.com/1337isnot1337/bsd-further/pull/1189> A chart factor has fourth power one, so its cube normalizes the raw rotation. The two quadratic factors cancel in each Kummer column. A single lemma handles maps of points and grids. OpenAI Codex and Cinna Davis updated three deprecated conditional rewrites in the chart proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1190> A basis chosen from the path values determines the transport map. The common trace gives the same pairings on basis paths and then on all paths.
* <https://github.com/1337isnot1337/bsd-further/pull/1191> The skew factor exchanges blocks while the unitary factor preserves them, giving the reciprocal entries in the low block by orthogonality. The fee bound uses the mass of the high-column indicator. OpenAI Codex and Cinna Davis updated two deprecated conditional rewrites in the shear proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1193> Product extensionality proves the scalar law for the core. The first coordinate is definitional, and the action law for the second coordinate applies at zero.
* <https://github.com/1337isnot1337/bsd-further/pull/1194> Row selection and associativity of the dot product prove multiplication of matrix units. The diagonal dot product identity gives the evaluation formula.
* <https://github.com/1337isnot1337/bsd-further/pull/1198> Rational homogeneity fixes the slope on the rationals. Monotonicity traps each value between the limits along two rational sequences, so the same slope works on the reals.
* <https://github.com/1337isnot1337/bsd-further/pull/1203> Jointly injective coordinates reduce the action laws to the projection formula on a scaled cell. Sequence evaluation and Witt ghost maps both satisfy it. The sequence argument reuses disjointness of the cut fence. OpenAI Codex and Cinna Davis kept the common coordinate construction and omitted the two action fields derived in <https://github.com/1337isnot1337/bsd-further/pull/1149>.
* <https://github.com/1337isnot1337/bsd-further/pull/1206> Obtained a minimal feasible price by taking the pointwise infimum along a directed family. Testing one label at a time and substituting a tree at its marked copies gives the separation bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1211> Bounded the logarithm of the power by the square of the base parameter. This gives the exponential bound directly and removes the estimate on a factorial.

#### Kyle Reagle (kdreagle) with Claude Opus 5.6

* <https://github.com/1337isnot1337/bsd-further/pull/928> Found a shift eigenvector as a cluster point of normalized geometric sums. Transitivity of the orbit cone preserves earlier eigenvector equations as each new shift is treated. This replaces the separate eigenvector construction simplified in <https://github.com/1337isnot1337/bsd-further/pull/913>. OpenAI Codex and Cinna Davis kept the orbit argument when combining the two proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/929> Stated the rules for Gaussian mean width once in TensorRate. The diagonal price and the other width constructions now use the same estimates. OpenAI Codex and Cinna Davis updated the overview to point to the common width lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/930> Applied the proved code, path and incidence facts throughout C11. The Join comparison checks the arguments of all three providers before removing them from the old wiring. OpenAI Codex and Cinna Davis reconciled the C11 changes with the existing Join checks.
* <https://github.com/1337isnot1337/bsd-further/pull/936> Applied the cut, displacement, score and angle laws directly, along with the corresponding results for geometry, rows, local flatness and records. The Join comparison checks the original arguments before merging repeated inputs. OpenAI Codex and Cinna Davis kept the rank difference argument, checked the combined Join inputs and removed an unused flag construction assumption from the clipping proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/953> Replaced the dual sheet, drum, wall, packet and jet assumptions by the theorems that prove them. The Join comparison checks the input order before projection. OpenAI Codex and Cinna Davis checked the original inputs before projection, updated the cone fee bounds and removed the strictness assumption from refill monotonicity.
* <https://github.com/1337isnot1337/bsd-further/pull/954> Used the prism and spectral world theorems directly. The original prism inputs are checked before expanding the Join proof. OpenAI Codex and Cinna Davis kept the direct transport proof and checked the prism arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/957> Replaced the class field, Galois and trace assumptions with their proofs. The density check now covers reciprocity, the score and Frobenius density, and the Rankin check no longer assumes a scout. OpenAI Codex and Cinna Davis updated the density and Rankin tests to use the direct proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/958> Used the proved pencil, vertical marker and phase results. The Join comparison now checks the original phase inputs before discarding the corresponding providers. OpenAI Codex and Cinna Davis kept the pencil intersection proof and checked the original phase inputs.
* <https://github.com/1337isnot1337/bsd-further/pull/974> Decoded an entire matrix column at once. Unit columns give the slot equations, and pairing a row with a column gives composition.
* <https://github.com/1337isnot1337/bsd-further/pull/975> Estimated the coefficients of elliptic curve sections directly on a large circle. The pole orders supply the exponents.
* <https://github.com/1337isnot1337/bsd-further/pull/977> Used direct arguments for three archimedean estimates and shared the facts about restricted products among the local proofs. OpenAI Codex and Cinna Davis reconciled the row changes and restored the attribution on two source files.
* <https://github.com/1337isnot1337/bsd-further/pull/978> Extended the price functional to a measure on the sphere. Triangle integrals determine this measure and the mean width measure, so the two prices agree.
* <https://github.com/1337isnot1337/bsd-further/pull/1063> Shared the surjectivity of the standard map for finite types and reused other repeated estimates in RankCircuits.
* <https://github.com/1337isnot1337/bsd-further/pull/1070> Proved the dilation and shift laws for isometries once. Applied the original score bounds directly and removed the remaining score wrappers. The tensor price argument now needs only the wire geometry law as an input. OpenAI Codex and Cinna Davis kept the diagonal toll estimate and the passive center argument, made the book valuation explicit in the change of units and applied the drift and box identities directly in the grid proof. The transfer bound now uses symmetry and the ordered distance formula.
* <https://github.com/1337isnot1337/bsd-further/pull/1072> Removed declarations that the proof no longer uses, including lemmas on the vanishing order of the Serre derivative and instances for maps of subobjects and quotients.

#### Teran Upchurch (TeranUpchurch)

* <https://github.com/1337isnot1337/bsd-further/pull/963> Used the pivot from the LDL decomposition to remove a positive rank-one term and make the residual wall vanish at the selected coordinate.
* <https://github.com/1337isnot1337/bsd-further/pull/965> Compared the sums of successive differences on the two intervals. Monotonicity puts the slope at the shared endpoint between the two secants.
* <https://github.com/1337isnot1337/bsd-further/pull/966> Evaluated the formal binomial inverse at a nilpotent element. The series truncates, so its constant coefficient gives the finite inverse identity.
* <https://github.com/1337isnot1337/bsd-further/pull/967> Selected the active mode with a single finite sum. Nilpotence gives zero when the selected index is beyond the truncation.
* <https://github.com/1337isnot1337/bsd-further/pull/968> Used the ultrametric finite-sum estimate to bound the scalar charge by one term.
* <https://github.com/1337isnot1337/bsd-further/pull/969> Used the fundamental domain of the column lattice for the tiling, its volume and the unique translate containing each point.
* <https://github.com/1337isnot1337/bsd-further/pull/970> Compared the probe matrices on the axes that support both of them. All other entries vanish by the support conditions.
* <https://github.com/1337isnot1337/bsd-further/pull/971> Used the Euclidean ball volume formula in the original dimension for both root mean square bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/972> Derived the other placements in a cash certificate by commuting the summands or factors.
* <https://github.com/1337isnot1337/bsd-further/pull/973> Proved one induction principle for the inverse-closed subring and applied it to the four closure arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1060> Used the same Woodbury identity for both signs of the covariance update and the Schur complement formula for the site offset.

#### OpenAI Codex and Cinna Davis (1337isnot1337)

* <https://github.com/1337isnot1337/bsd-further/pull/1076> Used the relabeling equivalence for arbitrary layouts in the fan price estimate. This removes a duplicate proof at one layout and avoids rewriting a dependent index.
* <https://github.com/1337isnot1337/bsd-further/pull/1207> Narrowed the assumptions in callers of the diagonal pack lemmas. The flattening proof only needs the diagonal laws. Witness recovery still requires freeness, and calibration retains the shift and optimality assumptions.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/990> Used the short exact sequence from the kernel on a cut to its image for both dimension calculations.
* <https://github.com/1337isnot1337/bsd-further/pull/991> Shared the six operations for building and combining decks between the printer and the table.
* <https://github.com/1337isnot1337/bsd-further/pull/1199> Moved the nine common conditions on a variation network into `Frame`. The validity proof inherits them and adds the two epimorphism conditions, both anchor conditions and the factorization.
* <https://github.com/1337isnot1337/bsd-further/pull/1208> Removed the unused finite support lemma for displacements. The coalescing argument still uses the finite set of scores.
* <https://github.com/1337isnot1337/bsd-further/pull/1210> Removed the unused operation that precomposed a grid with algebra maps, its evaluation rule and the cohomology equivalence for equal bundles.
* <https://github.com/1337isnot1337/bsd-further/pull/1212> Removed a recurrence for the theta sum and two unused steps for the Lambert expansion. The torsion proof still obtains the expansion directly from the point lying off the lattice.

#### Almantas Zemblys (rEphEOn)

* <https://github.com/1337isnot1337/bsd-further/pull/959> Moved each auxiliary row at its own mesh speed. Intersecting it with the primary row at the start makes the shear fix the initial stack.
* <https://github.com/1337isnot1337/bsd-further/pull/960> Reflected the sampled cuts using complements on adjacent mesh intervals. Modularity gives the full cut at zero, and complementarity rules out positive cuts. OpenAI Codex and Cinna Davis adapted the reflection proof to the direct cut and duality results.
* <https://github.com/1337isnot1337/bsd-further/pull/961> Used the detector digit itself as the new register. A fixed alphabet and one signed edge suffice to control all its shifts. OpenAI Codex and Cinna Davis combined the detector argument with the direct wall and duality proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/962> Bounded the logarithmic loss using a one-sided cap on depth. One fee estimate now covers the fixed detector, the high strike and the dyadic grid.
* <https://github.com/1337isnot1337/bsd-further/pull/964> Priced the prediction errors for individual labels and passed to their simultaneous limits. A geometric mean bound then isolates two labels for the collision. OpenAI Codex and Cinna Davis used the budget laws for individual labels before passing to the limit.
* <https://github.com/1337isnot1337/bsd-further/pull/976> Tested the tensor probes on generators. The squared distance between the shifted lower corner and the upper corner gives the required bound before completion. OpenAI Codex and Cinna Davis combined the clipped tensor tests with the displacement proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/979> Used one box of gate words to compare all the requested actions at once. A single passive center handles clipping and chord separation. OpenAI Codex and Cinna Davis corrected the row and size descriptions and recorded the origin of the segment proofs.

### 55 pull requests merged through 6d8b2c80

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1195> Conjugating a permutation by the encoding links proves the arrow identities. Transport along a link gives the metric laws for readings. This leaves six of the original 26 fields in `Enc.Laws`.
* <https://github.com/1337isnot1337/bsd-further/pull/1202> Kept the price fixed throughout the volume proof. Equality of the hub scores at that price permits a change of rows, and convexity passes from each hub to the limit because the rent is shared.
* <https://github.com/1337isnot1337/bsd-further/pull/1213> Dropped the requirement that a reading send the right unitor to the identity. The constructions use the left unitor and only carried the other law forward to each new reading.
* <https://github.com/1337isnot1337/bsd-further/pull/1216> Separated the prescribed upper bounds from strict violations of the lower bounds in the monoid of object and price pairs. The power unit makes the resulting price finite, and totality gives the join law.
* <https://github.com/1337isnot1337/bsd-further/pull/1219> Maximized the additive relation of affordable earnings starting from zero pay. The supremum defines the credit. Trying to exceed it produces the blocking witness needed for tightness.
* <https://github.com/1337isnot1337/bsd-further/pull/1220> Used the phase basis as the kernel law and derived the slot, tape, regularity and cost estimates from it. The specialization step now follows directly from the basis.
* <https://github.com/1337isnot1337/bsd-further/pull/1221> Constructed the bare ultralimit on tight points directly by applying each ray to the underlying point. The shear identity gives monotonicity without a second structure on the full web.
* <https://github.com/1337isnot1337/bsd-further/pull/1224> Used a good ultrafilter on requests with the sample plane as the inner factor. Local witnesses give simultaneous representatives. Falling back to zero outside the root bound makes the stage valid everywhere.
* <https://github.com/1337isnot1337/bsd-further/pull/1225> Applied the sky estimates to the calibration directly. For a kernel, its sky witness supplies the volume identity and the five estimates previously collected in a separate law.
* <https://github.com/1337isnot1337/bsd-further/pull/1226> Used the probability measure on the support for the evaluation space and its length. The restriction map already has the needed continuity, distribution and surjectivity.
* <https://github.com/1337isnot1337/bsd-further/pull/1227> Derived the winning bid and its minimum price from the auction. The grading and product inequalities now give the weight and rebate bounds without an intermediate pool.
* <https://github.com/1337isnot1337/bsd-further/pull/1228> Took scale, desk and alignment identities directly from the glue laws. The remaining interface only supplies a realization of the reversed pairing.
* <https://github.com/1337isnot1337/bsd-further/pull/1230> Used integrability of the fee against zero to show that each image point lies at finite distance from zero in the existing completion. The area formula gives the squared distance between two points as twice the integral of their fee.
* <https://github.com/1337isnot1337/bsd-further/pull/1231> Derived the bound on the number of tasks from the particle budget. The sharper obstruction reduces the exponent in each clock step from `9 + 20T` to `6 + 9T` for T rounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1232> Put the cut events on a maximal flat directly in the score law. The distributions, moments and arithmetic identities of the scores now follow from those events without a second record.
* <https://github.com/1337isnot1337/bsd-further/pull/1235> Averaged the separation bound over all boards in the slot experiment. Its affine dependence on total debt removes the cutoff and improves the width factor from `1/10^10` to `1/32768`.

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1217> Wrote risk as the infimum of the continuous costs on a segment. A common lower bound gives upper semicontinuity and measurability. The two threshold cases share the same cancellation at the cut. OpenAI Codex and Cinna Davis used ordinary local proofs of nonemptiness in the two infimum arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1222> Used shift stability to prove that adjoining an element twice leaves the span unchanged. Explicit product rearrangements and cancellation of nonzero weights replace the rotation option in the Silk tactic.
* <https://github.com/1337isnot1337/bsd-further/pull/1223> Used Dickson polynomials for the interpolation moments and a nonsplit period for the exponent shift. The common eigenspace identity gives the projector laws, and binary deviations count the labels.
* <https://github.com/1337isnot1337/bsd-further/pull/1229> Compared both quadratic forms along a single direction with first coordinate one. The normal component contributes zero, and the second polarization map gives the scaling identities.
* <https://github.com/1337isnot1337/bsd-further/pull/1233> Applied the circuit loop bound to successive binary prefixes. Composing circuits shows that selecting outputs or retaining inputs costs no extra gates.
* <https://github.com/1337isnot1337/bsd-further/pull/1234> Wrote the rounding modulus as a sum of nonnegative bills for reciprocal primes. Subtracting the modulus from the rounded divisor gives the degree estimate by pointwise comparison.
* <https://github.com/1337isnot1337/bsd-further/pull/1236> Used the mean square estimate for a weight-two cusp form to bound the sum of squared normalized coefficients at squarefree indices in a dyadic interval. After one factor telescopes, the remaining Rankin product dominates a positive multiple of a harmonic sum.
* <https://github.com/1337isnot1337/bsd-further/pull/1237> Compared the initial rays in the Frobenius recurrence. Equality at the initial ray allows the same proof to handle both cases.
* <https://github.com/1337isnot1337/bsd-further/pull/1238> Used determinant injectivity and the ultrametric bound on a sum in the Workshop arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1239> Built amplification with complementary products and applied the existence of the required window directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1240> Derived the bound for a separated grid by averaging the rows.
* <https://github.com/1337isnot1337/bsd-further/pull/1242> Derived the rectangle box identities from local congruences and the divisibility relations between the exponents.
* <https://github.com/1337isnot1337/bsd-further/pull/1244> Restricted supported quaternion matrices to their finite rectangle and proved that restriction is injective. An outer product expansion and Cauchy–Schwarz give the Frobenius product bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1246> Generated the sign masks for products and logarithmic order from lists of sign patterns. Both tables now use the same registration procedure. OpenAI Codex and Cinna Davis named the zero-sign mask explicitly in both tables to avoid a constructor-name warning.
* <https://github.com/1337isnot1337/bsd-further/pull/1247> Used perpendicular packets and the dual epimorphism to transport increasing fans. The same length scaling identity now handles specialization of stable cuts and packet rectangles.
* <https://github.com/1337isnot1337/bsd-further/pull/1248> Proved a balance identity for each task and test function. Costs give the expenditure bound, and color indicators bound the support of the remaining particles. OpenAI Codex and Cinna Davis updated the conditional lemma in the supply proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1249> Constructed the mean using the cone generated by bounded functions that dominate a test. The cone contains the bounded nonnegative functions needed for positivity.
* <https://github.com/1337isnot1337/bsd-further/pull/1250> Factored the gain after the Behrend loss in the triangle width estimate. Both factors grow without bound under the existing strict inequality on the width gap.
* <https://github.com/1337isnot1337/bsd-further/pull/1252> Extended each finite tuple by the identity outside its coordinates. The coordinate maps prove continuity, and restricted product boxes give the patches. OpenAI Codex and Cinna Davis updated the two dependent conditional lemmas for the extension.
* <https://github.com/1337isnot1337/bsd-further/pull/1253> Used divisibility in a principal ideal to prove the wall bound. A common scaling lemma handles the exponents in the multiplication argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1255> Counted rows by level and auxiliary rows by transition, giving the support bound (2k + 1)n. Permutation invariance lets the successive means telescope.
* <https://github.com/1337isnot1337/bsd-further/pull/1256> Computed subquotient rank as the difference of two cut lengths. A common induction on kernels and direct images proves the three cut properties.
* <https://github.com/1337isnot1337/bsd-further/pull/1257> Took the marker step t² and twist 1/t together as positive rational t tends to zero. Both delay terms vanish in the mixed defect comparison.
* <https://github.com/1337isnot1337/bsd-further/pull/1259> Obtained vague limits from convergence of the marginals. A compact set has at most the mass of its image under the continuous projection, so the marginal bounds also control the original measures.
* <https://github.com/1337isnot1337/bsd-further/pull/1260> Used absolute row sums to transfer the inverse Pascal height bound, mask support for products and the image of a composition for both rank bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1261> Grouped tensor words by realized multiplicities and restricted the label to each fiber. A shared coordinate expansion supplies the overhead and label arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1263> Defined the section as the supremum of passing cuts. The greedy estimate shows that this cut passes, and the zero-price limit gives its length at every translate.
* <https://github.com/1337isnot1337/bsd-further/pull/1265> Chose a near-maximal ratio of squared norm to positive variance, bounded the zero-variance case and normalized the whole batch once.
* <https://github.com/1337isnot1337/bsd-further/pull/1266> Lifted both edge maps through the same actor hull before taking linear combinations of the coordinates.
* <https://github.com/1337isnot1337/bsd-further/pull/1267> Used the sub-Gaussian moment bound for dependent Gaussian sums and for both Chernoff estimates.

#### OpenAI Codex and Cinna Davis (1337isnot1337)

* <https://github.com/1337isnot1337/bsd-further/pull/1245> Used the tuple of identities in PlateBuild.inter and the common coordinate injection with explicit arity and coherence in Forge.framePi. This repairs two indirect callers of the functions removed in <https://github.com/1337isnot1337/bsd-further/pull/1197>.
* <https://github.com/1337isnot1337/bsd-further/pull/1262> Added modification notices to `Moment.Glue` and `Print.Factory` and changed the local `Laws` binding in the line check from `letI` to `let`.
* <https://github.com/1337isnot1337/bsd-further/pull/1268> Preserved the named locality argument to `Places.len_eval`. The restriction formula still uses only the bound.

#### Almantas Zemblys (rEphEOn)

* <https://github.com/1337isnot1337/bsd-further/pull/1241> Lowered the tilted strike, used the coarse bound to choose a net and recovered the sharp estimate on the same diagonal.
* <https://github.com/1337isnot1337/bsd-further/pull/1243> Used one rank budget for clipping, deletion and dispersion. With h slots per group, the clipping threshold is h² and the shift factor is h⁴. The proof takes h equal to 2^93. OpenAI Codex and Cinna Davis retained the stronger 1/32768 bound from <https://github.com/1337isnot1337/bsd-further/pull/1235> when combining the two slot arguments.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1205> Removed the unused reindexing rules for scored mass and column tolls. OpenAI Codex and Cinna Davis reconciled these removals with the new volume argument in <https://github.com/1337isnot1337/bsd-further/pull/1202>.
* <https://github.com/1337isnot1337/bsd-further/pull/1251> Removed the unused Hall.crossRow and Hall.ap_cross lemmas from the segment argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1254> Removed the unused disjoint_colSpace_iff_split and colProj_eq_iff lemmas from the matrix rank argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1258> Removed the unused mix_chord and act_halfChord lemmas. The isometry and chord results already give both identities.

### 5 pull requests merged through c0c20290

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1269> Computed the coefficient of `X^j` in two ways. Grouping the apex slots gave a block triangular determinant and avoided a separate permutation sign.
* <https://github.com/1337isnot1337/bsd-further/pull/1270> Cancelled the overlap between two translated intervals. The two endpoint integrals give the shift estimate used for interleaving and regret.
* <https://github.com/1337isnot1337/bsd-further/pull/1272> Moved a finite pattern away from a forbidden set by swaps within each kind. The shift fixes forbidden points outside the pattern and preserves the ranks of good probes.
* <https://github.com/1337isnot1337/bsd-further/pull/1273> Proved tensor multiplication on representatives and used monotonicity for restriction. One normalized label identity gives both the label price and its width.
* <https://github.com/1337isnot1337/bsd-further/pull/1274> Lifted the identity locally to the graph and descended the second projection along a cover. The same lifting lemma proves the weak pullback property. The inverse image of the bottom cut gives preservation of monomorphisms.

### 2 pull requests merged through f99e24a0

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1276> Lifted representatives directly from the residue fields. Each new color doubles the exponent of the modulus. Choosing a sign in each residue field and lifting by the Chinese remainder theorem gives two units with the required sum. OpenAI Codex and Cinna Davis simplified the contradiction in the case where the residue differs from one.

#### OpenAI Codex and Cinna Davis (1337isnot1337)

* <https://github.com/1337isnot1337/bsd-further/pull/1277> Kept the Galois hypothesis on the formula for the volume of the lock. The slit bounds use the local box estimates from <https://github.com/1337isnot1337/bsd-further/pull/1242> without that hypothesis.

### 4 pull requests merged through 9366ae5b

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1278> Bounded a dot product against a vector with at most one nonzero entry. The same estimate gives the bounds for scalar and gate entries.
* <https://github.com/1337isnot1337/bsd-further/pull/1280> Pulled the left noise back along the sampling map. The frozen samples keep the required covariance, and the closed ball bound passes to the limit. OpenAI Codex and Cinna Davis used an ordinary local binding for the finiteness of the spectator index.
* <https://github.com/1337isnot1337/bsd-further/pull/1281> Maximized the score over signed choices of coordinates. Adding or subtracting copies on disjoint supports stays within this finite family. OpenAI Codex and Cinna Davis used an ordinary local binding for the default signed coordinate choice.
* <https://github.com/1337isnot1337/bsd-further/pull/1282> Bounded each level of the mixer score by twice the square of the total load. The zero Walsh frequency accounts for the total. The sum of squares of the parts is at most the square of their sum.

### Strong BSD (family 387)

In [PR #1196](https://github.com/1337isnot1337/bsd-further/pull/1196), OpenAI Codex and Cinna Davis (1337isnot1337) packaged eleven [OpenAI Math family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) solutions in a separate Lake project. OpenAI supplied the proofs, reference statements and configurations. The [local check](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/lean/checks/Proof.lean) verifies that each exported name denotes a theorem and checks its axiom dependencies. See [what we checked](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/OPENAI-387.md#what-we-checked) for results and limitations. None of these modules enter the weak BSD counts.

In [PR #1802](https://github.com/1337isnot1337/bsd-further/pull/1802), OpenAI Codex and Cinna Davis (1337isnot1337) updated the separate family 387 project to OpenAI Math [a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean). In the six revised files, OpenAI generalized the norm and wild inertia lemmas to local fields and used defining equations for the two projections in the realization argument. These changes leave the weak BSD proof unchanged.

### 34 pull requests merged through e0017652

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1283> Used the determinant of left multiplication as a multiplicative character. Local finiteness and absolute continuity give the Haar measure without a Hausdorff assumption on the group.
* <https://github.com/1337isnot1337/bsd-further/pull/1284> Extended the secant bound by one endpoint at a time. The new slope bounds every slope in the initial segment. The numerator bound for a rational number locates its point on the grid.
* <https://github.com/1337isnot1337/bsd-further/pull/1285> Obtained the join estimates by reversing the order. Taking the limit of the directed lower bounds gives the infimum. In a bounded lattice the same construction covers the empty set.
* <https://github.com/1337isnot1337/bsd-further/pull/1287> Chose the inverse of the square factor for the reset. Pulling back the square identity by this inverse gives the normalized form and preserves positivity.
* <https://github.com/1337isnot1337/bsd-further/pull/1288> Differentiated the series restricted to exponents at least three. Absolute convergence at 2/5 leaves room to differentiate at 1/2. Only finitely many lower powers need separate treatment.
* <https://github.com/1337isnot1337/bsd-further/pull/1289> Used a smooth bump supported in the prescribed neighborhood. Compact support controls the shifted tails, and comparison of hyperbolic cosines gives the cutoff for the wave.
* <https://github.com/1337isnot1337/bsd-further/pull/1291> Used the linear sum equivalence to pair a tuple of forms with a tuple of vectors. Evaluating a vector supported on one stripe recovers each individual condition.
* <https://github.com/1337isnot1337/bsd-further/pull/1292> Applied joint convexity to the tuple of all vertices at once. Each coordinate belongs to the convex hull by the support bound, so the whole tuple satisfies the price bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1293> Recovered a missing mode from the shell’s fixed energy. Removing a mode then bounds the number of labels by the preceding state count and gives both logarithmic rates.
* <https://github.com/1337isnot1337/bsd-further/pull/1294> Closed the alphabet under replacement of its residue coordinate. Shifting that coordinate permutes the enlarged alphabet and proves balance.
* <https://github.com/1337isnot1337/bsd-further/pull/1295> Averaged each covector pointwise and interchanged the arguments of the resulting bilinear map. Finite-dimensional biduality recovers the vector average.
* <https://github.com/1337isnot1337/bsd-further/pull/1296> Applied the volume induction to the edges away from the vertex and again to the contracted graph. The total perturbation controls the remaining cost.
* <https://github.com/1337isnot1337/bsd-further/pull/1297> Enumerated the finite order in increasing order. The successive differences of the prefix values telescope, including for an empty order.
* <https://github.com/1337isnot1337/bsd-further/pull/1298> Composed the maps in covariance pullbacks before expanding the matrix products. The two signs cancel in the residual, and selection recovers the specified block.
* <https://github.com/1337isnot1337/bsd-further/pull/1299> Added a projected coordinate to a single row. This operation is invertible even when the two rows coincide, in which case it doubles that row.
* <https://github.com/1337isnot1337/bsd-further/pull/1300> Read positivity and the floor from the residual at the identity. Adding empty anchors preserves this residual, and selecting the original coordinates recovers the floor.
* <https://github.com/1337isnot1337/bsd-further/pull/1301> Assembled the continuous residue homomorphism from its prime-power coordinates using Mathlib’s Chinese remainder equivalence. The same equivalence reduces equality to those coordinates.
* <https://github.com/1337isnot1337/bsd-further/pull/1302> Bounded the mixed tests by two inclusions and used the valuation inequality. Pullback applies the existing gap inequality to the inclusion of boxes.
* <https://github.com/1337isnot1337/bsd-further/pull/1303> Bounded the third derivative of the characteristic function by the third absolute moment. Moving the Taylor center gives the error bound. One weighted integral of call and put payoffs gives the moment.
* <https://github.com/1337isnot1337/bsd-further/pull/1304> Defined the primary group action using the least exponent that kills each element. Compatibility of residues permits any larger exponent, so one common exponent suffices for additivity.
* <https://github.com/1337isnot1337/bsd-further/pull/1305> Viewed gluing as a map from the product with unit weights. Summing the block gap bounds makes the general push of a filtration applicable.
* <https://github.com/1337isnot1337/bsd-further/pull/1306> Compared the two expansions at the same coordinate to show that mixing commutes with packing. A face permutation is the pullback by the inverse relabeling.
* <https://github.com/1337isnot1337/bsd-further/pull/1307> Swept each diagonal from the second axis. A single induction bounds the height and price and identifies the overlap credited to the next row. Nonnegative credits and divergence of the harmonic series then bound the limiting price.
* <https://github.com/1337isnot1337/bsd-further/pull/1308> Rescaled both the integration variable and the call values to show that distances scale linearly. Comparing chords from zero then identifies each ray of flags.
* <https://github.com/1337isnot1337/bsd-further/pull/1309> Used additive stabilizers for the coordinate shifts and periods. In the composition law, symmetry pairs the two cross terms and their signs cancel.
* <https://github.com/1337isnot1337/bsd-further/pull/1310> Transported the linear structure on block forms and substitutions from their matrix coordinates. Projection and evaluation still act block by block.
* <https://github.com/1337isnot1337/bsd-further/pull/1311> Identified matrix families with a rational submodule by clearing denominators uniformly. Products of the original denominators work for sums and scalar multiples.
* <https://github.com/1337isnot1337/bsd-further/pull/1312> Constructed the two plans from the same decomposition. Exchanging the two steps and starting with zero widths gives the second plan.
* <https://github.com/1337isnot1337/bsd-further/pull/1313> Collected orthonormal bases of the joint eigenspaces and pulled them back through the injection. The resulting expansion gives the coefficient bound and countability.
* <https://github.com/1337isnot1337/bsd-further/pull/1314> Used the complementary cell with offset −1 for a negative coefficient. A common set of full measure identifies the representatives of the finite sum.
* <https://github.com/1337isnot1337/bsd-further/pull/1315> Chose a smallest finite set of score differences obtainable by folding. Any two distinct values would merge under a suitable fold, so a final fold yields agreement. Rational cuts place almost every score on the grid.
* <https://github.com/1337isnot1337/bsd-further/pull/1316> Identified maps compatible with grids as an additive subgroup of the pointwise functions. Transporting this group structure preserves evaluation and composition.
* <https://github.com/1337isnot1337/bsd-further/pull/1317> Expanded the slab endpoints and reduced the trim in a single dominated limit. Distance preservation lets the sorting result for monotone maps handle the isometric case.
* <https://github.com/1337isnot1337/bsd-further/pull/1318> Carried the energy estimate and almost everywhere agreement to the left of each mesh edge through one induction. Compactness supplies a final edge beyond the support.

### 54 pull requests merged through a7215d7a

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1319> Used transvection induction to prove the determinant-one subgroup lies in the image. Clearing the upper left entry of a given element produces a conjugation from upper to lower transvections.
* <https://github.com/1337isnot1337/bsd-further/pull/1320> Averaged one approximate comparison at the endpoints of the other. Nonnegativity of the remaining squared distances gives the bound needed for convergence.
* <https://github.com/1337isnot1337/bsd-further/pull/1321> Bounded the clipping error on both tails with a scaled exponential. Choosing a larger scale for small variance gives the sharper rounding bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1322> Built the window maps from the standard projections and inclusions. Restriction of scalars gives the one-slot fiber its rational module structure.
* <https://github.com/1337isnot1337/bsd-further/pull/1323> Computed the relative norm using the equivalence of fractional ideal quotients. Translation by a representative identifies each fiber with the smaller lattice.
* <https://github.com/1337isnot1337/bsd-further/pull/1324> Expressed matrices with finite rectangular support and matrices fixed by the adjoint as submodules. Transferring the group and module structures preserves the pointwise operations.
* <https://github.com/1337isnot1337/bsd-further/pull/1325> Separated the chosen coordinate from its complement in the product measure. Replacing the coordinate by an independent sample and reassembling the product preserves the noise law.
* <https://github.com/1337isnot1337/bsd-further/pull/1326> Proved the two-slot formula for meets and obtained the join formula by reversing the orders and exchanging the slots.
* <https://github.com/1337isnot1337/bsd-further/pull/1327> Lifted multiplication to the additive and order maps on the real line with a bottom element. These maps preserve finite sums, and positive scaling is an order isomorphism.
* <https://github.com/1337isnot1337/bsd-further/pull/1328> Bounded the truncation error for a Gaussian call by the second moment. Evaluating the score law shows that the upper cut attains the indicator bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1329> Split the new step from the old staircase on the measurable set where the new layer is higher. The two pieces have disjoint supports. Monotone convergence gives the limit of their masses.
* <https://github.com/1337isnot1337/bsd-further/pull/1330> Selected a regular point whose fee is at most the interval average. Integrating the shifted nonnegative increments gives the comparison bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1331> Cleared a pole by multiplying by a power of the q parameter. The bounded expansion then applies throughout the upper half-plane, and shifting its indices back gives the Laurent series.
* <https://github.com/1337isnot1337/bsd-further/pull/1332> Compared call spreads using their right derivatives, which are the negatives of the open upper tail masses. One-sided indicator limits distinguish open from closed tails at atoms.
* <https://github.com/1337isnot1337/bsd-further/pull/1333> Acted on the conjugators of the prime powers. They form a coset of a centralizer in the finite normal subgroup, so coprimality yields a fixed point and hence a conjugator.
* <https://github.com/1337isnot1337/bsd-further/pull/1334> Bounded both signs of the integral error on one finite subdivision. The drops of the monotone function and the lengths of the subintervals telescope.
* <https://github.com/1337isnot1337/bsd-further/pull/1335> Integrated the positive part on its support. The integral over a moving upper tail tends to zero. Continuity of interval integrals handles the truncated moment on a positive interval.
* <https://github.com/1337isnot1337/bsd-further/pull/1336> Identified the coordinate projector from the selection matrix. It annihilates the overlap on the old pins. The formulas for a half give the legal configuration and the repeated block identity.
* <https://github.com/1337isnot1337/bsd-further/pull/1337> Factored the diagonal projection into restriction and extension by zero. The Vandermonde matrix on the selected coordinates is invertible, which gives the decoder.
* <https://github.com/1337isnot1337/bsd-further/pull/1338> Projected the origin onto the sublevel where the cost is at most negative one. Rescaling gives a supporting vector and a quadratic bound that singles out the minimizer. For a nonnegative cost the origin suffices.
* <https://github.com/1337isnot1337/bsd-further/pull/1339> Compared with zero data in the height stability estimate to bound the size of the minimizer. Applying the same estimate at one positive weight gives the distance formula on clean inputs.
* <https://github.com/1337isnot1337/bsd-further/pull/1340> Added a small constant to every matrix entry. Each column sum becomes positive, the off-diagonal entries stay negative and the action on vectors of sum zero stays the same.
* <https://github.com/1337isnot1337/bsd-further/pull/1341> Bounded the change in volume for each of two complementary orientations. Adding the inequalities counts every ordered pair once. A finite sum lemma also gives the bound for successive steps.
* <https://github.com/1337isnot1337/bsd-further/pull/1342> Obtained integrability of a nonnegative function from bounds on its increasing sublevel sets. Clipping a general test function to a bounded interval leaves an error controlled by its second moment.
* <https://github.com/1337isnot1337/bsd-further/pull/1343> Paired each element with the difference between the two sides of the distributive law. Monotonicity and the valuation identity force the distance between those sides to vanish.
* <https://github.com/1337isnot1337/bsd-further/pull/1344> Extended one side of a disjoint cut to a complement of the other. Composing the parent map with the corresponding projection fixes the chosen side and kills the opposite side.
* <https://github.com/1337isnot1337/bsd-further/pull/1345> Used the absolute norm of the ideal generated by the two inputs. The norm is a power of two and divides the required power. Ideal membership supplies the two coefficients.
* <https://github.com/1337isnot1337/bsd-further/pull/1346> Transported queries along a composite embedding by composing the extensions. The remaining fields agree by definition.
* <https://github.com/1337isnot1337/bsd-further/pull/1347> Expanded the quaternion in the chosen basis before applying the centering map. The Gram embedding uses the linear combination maps for the two finite families.
* <https://github.com/1337isnot1337/bsd-further/pull/1348> Constructed the two symmetric matrix pairings by composing matrix multiplication with the trace and pairing a vector with a matrix image. Both evaluation formulas remain definitional.
* <https://github.com/1337isnot1337/bsd-further/pull/1349> Chose the hinge breakpoint as the supremum of the gaps at positive rational arguments. Where the height is positive the gap is maximal, and where it vanishes the lower bound suffices.
* <https://github.com/1337isnot1337/bsd-further/pull/1350> Used QMat.cov_mul to move the covariance through the transfer matrix and compared the three selected matrix blocks directly. On the fiber the leaf vector is constant, which identifies the mixed block and the pivot block.
* <https://github.com/1337isnot1337/bsd-further/pull/1351> Collected the common endpoint in the two sums of slopes and applied midpoint convexity directly at the dyadic scale. The proof uses positivity before dividing by the second argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1352> Derived the right unit law by symmetry from the left unit law. Removed Compatible.right and Compatible.gen_right. No remaining in-tree caller depends on those helpers.
* <https://github.com/1337isnot1337/bsd-further/pull/1353> Proved continuity of the closed tail from the left using the integral of the constant function over an open interval. The secant bounds retain any mass at the strike.
* <https://github.com/1337isnot1337/bsd-further/pull/1354> Used the product equivalence to permute within each label. The off-diagonal proof uses a single witness and the involution to recover both endpoints, including the reverse orientation.
* <https://github.com/1337isnot1337/bsd-further/pull/1355> Used pointwise ring inverses in the ultrafilter germ and the constant-germ injection. Insertion of an index already in the finite set still gives the required equality.
* <https://github.com/1337isnot1337/bsd-further/pull/1356> Maximized the first grid error and bounded the second in the preceding column. Both first-index cases use the original initial estimates.
* <https://github.com/1337isnot1337/bsd-further/pull/1357> Moved row and column extensionality and the common embedding construction to the split module. Both gluing operations now use the same compatibility proof. PinEmb.compat_cols was removed and has no remaining in-tree callers.
* <https://github.com/1337isnot1337/bsd-further/pull/1358> Shared the projection formula for atoms without spread slots and used Desk.Joint to extend an individual embedding. Sub.adjoin, Sub.preserving and Sub.boardRest were removed. The new proof keeps the board restriction through the joint desk.
* <https://github.com/1337isnot1337/bsd-further/pull/1359> For a nontrivial rational denominator, a prime factor would give a norm strictly below one. Integrality at that prime makes the same denominator a unit, contradicting the strict bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1360> Projected the three barycenters onto the closed geodesically convex relation in the product metric. The sum of coordinate minima leaves zero squared distance to the projection. A nonempty index set supplies a point of the relation.
* <https://github.com/1337isnot1337/bsd-further/pull/1361> Located the valuation between neighboring powers. A strict upper bound would place the quotient strictly between the uniformizer and one, contradicting maximality in the subfield.
* <https://github.com/1337isnot1337/bsd-further/pull/1362> Used Pascal’s recurrence and telescoping to evaluate the nilpotent binomial sum. The boundary terms vanish by nilpotence and the zero binomial coefficient, so no inverse of a formal power series is needed.
* <https://github.com/1337isnot1337/bsd-further/pull/1363> Matched a frame as a dependent pair of an object and a link in each chart law. The frame abbreviation still gives the same pair. The existential decomposition lemma is no longer needed.
* <https://github.com/1337isnot1337/bsd-further/pull/1364> Restricted each pin embedding to the complement of disjoint columns with PinEmb.liftOff. The embedding keeps the same anchors, and compatibility follows by composing the two selection matrices.
* <https://github.com/1337isnot1337/bsd-further/pull/1365> Pulled the closed convex constraints back under the affine reflection. The linear range, fixed coordinates and nonnegative coordinates then use the same closed convex hull argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1366> Chose the first stage covering each finite subset. Inclusion makes that index monotone, which lets the incidence maps compose along the chain. The finite construction uses the full finite set directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1367> Took the infimum of values with labels strictly below the chosen level. Density of the real order gives continuity from the left. The construction works for unordered labels and preserves both end bounds on the lifted filtration.
* <https://github.com/1337isnot1337/bsd-further/pull/1368> Transported the laws through the surjections on arrows and objects. This checks the mirror and display identities on representatives, with the original source and target reversal.
* <https://github.com/1337isnot1337/bsd-further/pull/1369> Integrated the derivative of the Gaussian density times a linear weight. Its square remainder is nonnegative, which gives the lower tail bound. The constant weight gives the first moment identity without the higher moment recurrence.

#### OpenAI Codex and Cinna Davis (1337isnot1337)

* <https://github.com/1337isnot1337/bsd-further/pull/1440> Restored the parameter name `dg` in `Spy.fill` for callers that pass it by name. The transvection proof and the lemma’s assumptions are unchanged.
* <https://github.com/1337isnot1337/bsd-further/pull/1442> Restored the parameter name `ha` in `Square.tendsto_tailReal` after #1335. The shorter proof and its hypotheses remain unchanged. Both named and positional calls passed.
* <https://github.com/1337isnot1337/bsd-further/pull/1450> Applied the triangle inequality for differences in the variation bound, extended the trace estimate to empty finite types and dropped two unused hypotheses from a bid lemma.

### 43 pull requests merged through 9035eb10

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1370> Bisected each interval and added the estimates on both halves. The drops of the decreasing function telescope, so the error bound halves at each step and tends to zero.
* <https://github.com/1337isnot1337/bsd-further/pull/1371> Used the cardinality of the continuum to encode the decoders at level one. Restricted injectivity to the values in the range to bound the size of the catalogue.
* <https://github.com/1337isnot1337/bsd-further/pull/1372> Factored the first two moments over independent sets of coordinates. Centering cancels the mixed terms in the second moment and leaves the two original bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1373> Bounded the distance from the sharp cut to its ramp by the mass between the two cut levels. The thinness estimate now applies directly to that interval.
* <https://github.com/1337isnot1337/bsd-further/pull/1374> Used continuity on the support to extend by zero. A finite subcover and a subordinate partition of unity split the compactly supported function into terms covered by the local hypotheses.
* <https://github.com/1337isnot1337/bsd-further/pull/1375> Derived commutation for exits from distinct hues and for retagging from distinct hues at both endpoints. Injectivity supplies the needed distinctions for the anchor, pin and tray products.
* <https://github.com/1337isnot1337/bsd-further/pull/1376> Sorted the finite enumeration by rank and used the inverse permutation to break ties. Ranking the two summands this way also gives the separation needed in the centered construction.
* <https://github.com/1337isnot1337/bsd-further/pull/1377> Used a single maximality estimate for both the pivot row and the pivot column. An isolated entry cannot share either index with an eligible nonzero pivot.
* <https://github.com/1337isnot1337/bsd-further/pull/1378> Transferred the Cauchy estimate to the product filter using the specialization distance bound. The same argument handles a zero Lipschitz constant.
* <https://github.com/1337isnot1337/bsd-further/pull/1379> Integrated the finite sum for the call functions to get the weighted sum of squared distances. The pairing and chord identities follow without a separate displacement measure formula.
* <https://github.com/1337isnot1337/bsd-further/pull/1380> Used the Euclidean product metric to embed tensors. The variance estimate now controls the Cauchy sequence for the grading, and the drift inequality bounds the displacement under a shift.
* <https://github.com/1337isnot1337/bsd-further/pull/1381> Checked the simulation laws on object representatives and used surjectivity to transport them. The same argument handles the two projections and the additive law.
* <https://github.com/1337isnot1337/bsd-further/pull/1382> Identified the sources via their ranges and the targets via quotients by matching kernel relations. The lamp equivalence uses the kernel of the map from representatives.
* <https://github.com/1337isnot1337/bsd-further/pull/1383> Used units to telescope the ratios of positive leading determinants. Identified the new principal block by its range.
* <https://github.com/1337isnot1337/bsd-further/pull/1384> Derived the chart, restricted and weighted score integrals from the layer cake formula for finite measures.
* <https://github.com/1337isnot1337/bsd-further/pull/1385> Bounded the columns in orthonormal coordinates and derived the tile identities by reindexing block diagonal matrices.
* <https://github.com/1337isnot1337/bsd-further/pull/1386> Shared the convergence proof for radial chords and used one monotone limit lemma for ray pairings, distances and fees.
* <https://github.com/1337isnot1337/bsd-further/pull/1387> Extended the chart by the identity outside the open hemisphere and recovered each point by normalizing its image.
* <https://github.com/1337isnot1337/bsd-further/pull/1388> Chose measurable representatives that belong to the support almost everywhere and derived the observation limits by compactness and clipping.
* <https://github.com/1337isnot1337/bsd-further/pull/1389> Assembled the two maps of the pencil sequence from multiplication on sections and linear products and coproducts.
* <https://github.com/1337isnot1337/bsd-further/pull/1390> Paired the rung and shifted ladders before comparing payments, then derived the supremum ladder from the pair.
* <https://github.com/1337isnot1337/bsd-further/pull/1391> Averaged the pullbacks as operators and commuted evaluation with integration to prove the norm and surjectivity bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1392> Indexed the external coefficient estimate by the remaining evaluations and took the product of gauges on the complement.
* <https://github.com/1337isnot1337/bsd-further/pull/1393> Integrated the uniform Lipschitz estimate over the compact range of the noise and rescaled the bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1394> Constructed the retracts for regular kernels and cokernels using complementary projections on the fibers.
* <https://github.com/1337isnot1337/bsd-further/pull/1395> Identified the bottom and top of a concrete window using the kernel of the quotient and the range of the inclusion.
* <https://github.com/1337isnot1337/bsd-further/pull/1396> Projected the closed transverse graph isometrically and recovered longitude from the squared size after a unit slide.
* <https://github.com/1337isnot1337/bsd-further/pull/1397> Chose increasing and decreasing rational depth sequences directly from density and the strict endpoint gap.
* <https://github.com/1337isnot1337/bsd-further/pull/1398> Used the matrix right inverse criterion for surjectivity and extracted an injectivity proof from the left inverse.
* <https://github.com/1337isnot1337/bsd-further/pull/1399> Applied induction on finite sums directly to canonical and modeled line metrics.
* <https://github.com/1337isnot1337/bsd-further/pull/1400> Deduced the ray extension from the sum of cone flats. Kept the block algebra names as aliases and preserved the separate distributivity proof from PR 1343.
* <https://github.com/1337isnot1337/bsd-further/pull/1401> Transferred stability through a shared trimming argument. The two cuts use one-sided limits at zero in opposite directions.
* <https://github.com/1337isnot1337/bsd-further/pull/1402> Identified the inverse image of the maximal ideal to prove that the localized lift is a local homomorphism.
* <https://github.com/1337isnot1337/bsd-further/pull/1403> Combined the two affine evaluations using the tensor product universal property over a commutative test ring.
* <https://github.com/1337isnot1337/bsd-further/pull/1404> Derived upper semicontinuity of the summed reading degree from the finite sum theorem on the regular locus.
* <https://github.com/1337isnot1337/bsd-further/pull/1405> Canceled the fixed offsets and applied the cylinder loss estimate directly to pin and tray changes.
* <https://github.com/1337isnot1337/bsd-further/pull/1406> Used the same oriented layer integral for the first, second and mixed moments of random endpoints. Preserved the left continuity proof from PR 1353.
* <https://github.com/1337isnot1337/bsd-further/pull/1407> Tested rigid sections in the group of units and transported multiplication, inversion and uniqueness through evaluation.
* <https://github.com/1337isnot1337/bsd-further/pull/1408> Split and recombined word labels with the measurable equivalence for a sum of indices and applied the product cylinder formula.
* <https://github.com/1337isnot1337/bsd-further/pull/1409> Read the probability from the law of the composed variable and used addition in `MemLp` to bound sums.
* <https://github.com/1337isnot1337/bsd-further/pull/1410> Derived the width criterion from its defining fields and rewrote the dispersion and pooled width after widening.
* <https://github.com/1337isnot1337/bsd-further/pull/1411> Controlled the call-function error with bounded moments and obtained the scalar ultralimit from a compact interval.
* <https://github.com/1337isnot1337/bsd-further/pull/1412> Used the map and comap adjunction for term order, lattice and composition laws. Shared the amplified map estimate across lamp and zip bounds.

### 170 pull requests merged through 042aec8f

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1414> Subtracted a step function to make the track integrable at both ends. Translation cancels the integrable part of the shift.
* <https://github.com/1337isnot1337/bsd-further/pull/1416> Used an isometric translation to compare drift with the distance from zero. Applied the triangle inequality and symmetry to integer multiples.
* <https://github.com/1337isnot1337/bsd-further/pull/1419> Used the finite order of the divided difference to count the removed zero in the natural numbers, including the case of a repeated root.
* <https://github.com/1337isnot1337/bsd-further/pull/1421> Cleared denominators, extracted the integral content on a finite support and used Bézout coefficients for a primitive row. The first nonzero entry fixes the sign.
* <https://github.com/1337isnot1337/bsd-further/pull/1420> Summed the width changes in a single coordinate box between the pointwise minimum and maximum. Removed the unused `atOne_nonneg` helper.
* <https://github.com/1337isnot1337/bsd-further/pull/1422> Proved length and existence of a containing object together. Tracked registration in the induction that transports regularity.
* <https://github.com/1337isnot1337/bsd-further/pull/1423> Used the Euclidean product isometry for closedness and preserved the ladder core by passing eventual compatibility through a converging sequence.
* <https://github.com/1337isnot1337/bsd-further/pull/1413> Used one supporting line at a near maximizer of the squared ratio and bounded the imbalance by the slack on that segment.
* <https://github.com/1337isnot1337/bsd-further/pull/1418> Counted matrices by tables on finite rectangles and extended entries by zero. Transferred countability through the injective representations.
* <https://github.com/1337isnot1337/bsd-further/pull/1417> Extended the prescribed finite assignment to a permutation in the remaining infinite color class before choosing the paired axes.
* <https://github.com/1337isnot1337/bsd-further/pull/1415> Identified deletion of the final probe with selection along the left inclusion. Carried this identity through the selection bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1431> Integrated a pointwise square-root estimate on the bounded strip to bound the squared distance. The two functions vanish outside the strip.
* <https://github.com/1337isnot1337/bsd-further/pull/1432> Pulled the constant through the spread integral. Negation follows by scaling and the anchor case uses the existing kernel integral.
* <https://github.com/1337isnot1337/bsd-further/pull/1428> Reused the closed threshold test at a left limit for both zero and unit steps. The square-distance criterion still requires a finite first moment.
* <https://github.com/1337isnot1337/bsd-further/pull/1429> Used the matrix embedding for entrywise limits and continuity. Summed the column covariances to obtain addition and scaling of the diagonal.
* <https://github.com/1337isnot1337/bsd-further/pull/1425> Used one-sided Lipschitz bounds for the center and control with both points in the same neighborhood.
* <https://github.com/1337isnot1337/bsd-further/pull/1430> Scaled the four defining equations for the pseudoinverse and handled the zero scalar separately.
* <https://github.com/1337isnot1337/bsd-further/pull/1433> Derived Lipschitz estimates from one-sided bounds for the feasible score, charges and mixed increments. The mixed estimate stays inside the quarter-radius neighborhood.
* <https://github.com/1337isnot1337/bsd-further/pull/1424> Read a diagonal entry of the restricted inverse from the matrix product and handled the two disjoint blocks by cases.
* <https://github.com/1337isnot1337/bsd-further/pull/1426> Integrated each chain increment against the existing layer kernel to recover its signed coefficient.
* <https://github.com/1337isnot1337/bsd-further/pull/1427> Swapped two copies of the same host and averaged their flags to cancel the fee. The geometric error still tends to zero.
* <https://github.com/1337isnot1337/bsd-further/pull/1434> Shared the bound on powers of the peak polynomial and its decay off the peak. The nonatomic integral and discrete spectral sum still treat the peak separately.
* <https://github.com/1337isnot1337/bsd-further/pull/1435> Bounded the excess of one class by summing nonnegative excesses over all classes, then applied the limiting total weight.
* <https://github.com/1337isnot1337/bsd-further/pull/1436> Derived the shifted ray distance from the existing movement formula and kept both tent area formulas.
* <https://github.com/1337isnot1337/bsd-further/pull/1437> Approximated the closure point by a sequence whose distances sum to an arbitrarily small bound. The gap estimate for its join forces the infimum of the upper bounds to equal the point.
* <https://github.com/1337isnot1337/bsd-further/pull/1438> Used the score law’s second moment to integrate the pointwise tail bound. The cutoff calculation treats both values of the indicator.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1441> Removed the unused translation membership lemma and dilation identity for stacked boxes. Kept the forward translation rule and the descriptions of the stacked flag and its cuts.
* <https://github.com/1337isnot1337/bsd-further/pull/1443> Removed two unused lemmas about the archimedean value of the rounding divisor and the sphere support function of a sum. Kept the finite-place formula and the pointwise support identity.
* <https://github.com/1337isnot1337/bsd-further/pull/1447> Removed the unused `gate_sep` and `compare_ob` lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/1448> Removed `Mesh.edge_strictMono` and `IsDFan.rank_inf_of_mem`. Kept the edge limits and rank identities used by callers.
* <https://github.com/1337isnot1337/bsd-further/pull/1449> Removed `SLaw.Ici_antitone` and `Pens.map_reindex`. Kept the neighboring tail bounds and penalty identities.
* <https://github.com/1337isnot1337/bsd-further/pull/1453> Removed the unused `Board.n_le_push` and `Boat.base_draft` inequalities. Preserved the pointwise push formulas and prepaid bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1454> Removed the unused `pinProject_empty` and `ConeCost.objective_hn` lemmas. Preserved the empty window and plate formulas and the value and uniqueness results.
* <https://github.com/1337isnot1337/bsd-further/pull/1455> Removed the unused `Bank.commute_send` and `abs_binM_le` lemmas. Preserved zone membership and the scalar binomial and interpolation estimates.
* <https://github.com/1337isnot1337/bsd-further/pull/1456> Removed the unused `Filter.Tendsto.slFee` and `opack_arr` lemmas while preserving the head continuity and representation results.
* <https://github.com/1337isnot1337/bsd-further/pull/1460> Removed the unused longitude slide and Taylor series summation lemmas. The projection, paired slide and eventual summation results remain available.
* <https://github.com/1337isnot1337/bsd-further/pull/1475> Removed the unused lemmas `Grains.kills_away` and `Rail.strip_gaussian`. Kept the cut identity and strip velocity calculation.
* <https://github.com/1337isnot1337/bsd-further/pull/1481> Removed two unused theorems, `Ladder.cutDown` and `Filter.Tendsto.qmat_entry`. The coordinate maps remain continuous.
* <https://github.com/1337isnot1337/bsd-further/pull/1490> Removed the unused lemmas `arrow_symm` and `Sheet.Arr.On.strict_pair`.
* <https://github.com/1337isnot1337/bsd-further/pull/1495> Removed `pinBetween_empty` for empty interval products and `draft_eq` for one-stroke drafts.
* <https://github.com/1337isnot1337/bsd-further/pull/1498> Removed the unused lemmas `range_units` and `Grains.e_empty`.
* <https://github.com/1337isnot1337/bsd-further/pull/1509> Removed `pushF_ungrade` and `Para.polar_nsmul_left`. The box flag identity and additivity of the polar form give the same equalities.
* <https://github.com/1337isnot1337/bsd-further/pull/1518> Drops the two non-public imports of MixedBasic and Length.Product from MixedDetPen and Saturation.Embed. Both module headers, source notices, public imports and proof bodies are byte-for-byte unchanged.
* <https://github.com/1337isnot1337/bsd-further/pull/1529> Removed the unused `LocLen.Objects` import from `Euler.Eval` and the unused `Fam.Sums` import from `Interp.Tight`.

#### Almantas Zemblys (rEphEOn)

* <https://github.com/1337isnot1337/bsd-further/pull/1445> Carried the three-cut score inequality through exhaustion without the intermediate decomposition.
* <https://github.com/1337isnot1337/bsd-further/pull/1444> Lowered each local strike by the event charge, split the gluing data and summed the finite charge bounds. Removed the former ScorePSD layer.
* <https://github.com/1337isnot1337/bsd-further/pull/1451> Subdivided each diagonal step to extend exactness to every coefficient above one. Enlarged the four-curve test cube to radius 1/48 and improved the mixed term to −B/72.
* <https://github.com/1337isnot1337/bsd-further/pull/1446> Separated the active register and canceled the passive volume, retaining the size-dependent fee. Simultaneous shears reduce the number of rays in the segment witness.
* <https://github.com/1337isnot1337/bsd-further/pull/1468> Paid the deficit with the selected score using the reciprocal of the smaller of the price and half the positive lower bound. This one weight passes through selection and reindexing. Moved detection to the optimizer and removed the intermediate bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1470> Interpolated along a sum of walls to bound the rise by a multiple of a chord. Used the resulting one-sided limit and continuity at the endpoint for the deficit and ratio estimates.
* <https://github.com/1337isnot1337/bsd-further/pull/1472> Showed that changing a zero-pair spectator preserves the response. Approximated active widths from below and bounded the gap by one minus the relative determinant.
* <https://github.com/1337isnot1337/bsd-further/pull/1491> Changed `TestBox.center` to (3/20, 13/20, 1/4), adjusted `lin` and set `C` to 300000. The mixed coefficient is now −1/50. The statements of `moment`, `delta_law`, `Sample.upper` and `choose_scale` use 50 in place of 72. `Bound.has`, `Bound.inside` and `Bound.outside` split at 1/50. Removed `rad`, `rad_pos`, `rad_mem` and `center_mem`.
* <https://github.com/1337isnot1337/bsd-further/pull/1534> Chooses a mesh to control two drops and then a tolerance per step. A uniform bound of four on the combined drop and an upper bound on the number of steps control the error. One bound on a maximum gives both tolerances in the trident argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1536> Ordered lanes by score and coupled them by rank increments. Summation by parts replaces recursive allocation, a fourth-moment cutoff controls the tail, and two quadratic evaluations recover each matrix entry with a moment factor of `2 ^ j`.
* <https://github.com/1337isnot1337/bsd-further/pull/1537> Bounded the payoff change at the two endpoints. `Snap.err` keeps the signed gap at the lower endpoint and adds the positive part of the slope difference times the step mass, plus the perturbation allowance.
* <https://github.com/1337isnot1337/bsd-further/pull/1540> Absorbed the term proportional to the positive pulse gap directly in the estimate. Used compactness to make the endpoint and strike bounds uniform and the closed graph to bound the trace of nearby degrees.
* <https://github.com/1337isnot1337/bsd-further/pull/1547> Proved measurability of the pairing by testing the optimizer at one point against a continuous probe at the other. Integral bounds on either side then identify the average without differentiating the optimizer.
* <https://github.com/1337isnot1337/bsd-further/pull/1549> Applied the four-point bound at each step of a path from `-N z` to `N z`. Averaging over a single sample at each step bounds the loss by the grading defect and a variance term.
* <https://github.com/1337isnot1337/bsd-further/pull/1545> Selected Gaussian frames by imposing finitely many real tests at a time on dense sequences of candidates. Reindexed the C05 and C11 data using a free ultrafilter that can vary with the column count while keeping the moment bounds uniform.

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1457> Replaced a private filter with a shared flow error estimate. Ordered the radii to prove the distance formula and used separate Lipschitz bounds for slide continuity. OpenAI Codex and Cinna Davis reconciled the continuity proof with PR 1396.
* <https://github.com/1337isnot1337/bsd-further/pull/1458> Used linearity over algebra scalars to evaluate pure tensors in `branchEval_oe` and `branchEval_overVal`. Rewrote the additive case using pointwise addition.
* <https://github.com/1337isnot1337/bsd-further/pull/1459> Rewrote block extraction, multiplication and selection using adjoints and a composed embedding. OpenAI Codex and Cinna Davis kept the shared extensionality proofs from <https://github.com/1337isnot1337/bsd-further/pull/1357> to avoid a circular dependency.
* <https://github.com/1337isnot1337/bsd-further/pull/1461> Used eventual neighborhood membership to pass to the limit and compactness to find a cluster point. The clock dichotomy turns frequent visits into convergence. OpenAI Codex and Cinna Davis preserved the smaller credit interface from <https://github.com/1337isnot1337/bsd-further/pull/1219>.
* <https://github.com/1337isnot1337/bsd-further/pull/1462> Chose a constant representative for each finite standard value via the ultrafilter. Proved the permutation matrix identities directly on the transferred finite map.
* <https://github.com/1337isnot1337/bsd-further/pull/1463> Shared endpoint substitution between two bound searches in `wt`. The solver now transports the inequality directly along the equality with `Eq.substr`.
* <https://github.com/1337isnot1337/bsd-further/pull/1465> Used ordered natural scalar multiplication for positivity and vanishing. Derived the inverse rule from multiplication and cancellation, and commuted scalar actions to chain equalities.
* <https://github.com/1337isnot1337/bsd-further/pull/1464> Pulled the pulse back through a chart at a fixed point, used the map of a measure for translations and canceled the density under left multiplication. OpenAI Codex and Cinna Davis retained the determinant character and weaker hypotheses from the earlier Haar proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1467> Compared the integral against a single support value using half of the absolute integral as a lower bound. Passed both bounds to residues by taking nonnegative representatives before division.
* <https://github.com/1337isnot1337/bsd-further/pull/1469> Built the proof of the logarithm of each accumulated factor while dividing out generator powers. Shared the natural power identity with the squaring rule.
* <https://github.com/1337isnot1337/bsd-further/pull/1471> Compared increments using common supporting slopes. Bounded each hinge increment between two integrable slopes, used the existing tail limits for projections and proved constancy along bounded parallel runs by midpoint reflection.
* <https://github.com/1337isnot1337/bsd-further/pull/1473> Used maximal height and joint convexity to preserve the diameter while building the geodesic hull. Bounded each distance in the extension argument by two radii through the new site. OpenAI Codex and Cinna Davis updated the two conditional rewrites for Lean 4.34.1.
* <https://github.com/1337isnot1337/bsd-further/pull/1474> Chose the greatest low label whose upper interval spans the relation. Eliminating a bright label forces a larger one, which proves divisibility without recursion over the remaining labels.
* <https://github.com/1337isnot1337/bsd-further/pull/1476> Applied the modular law to isolate the kernel summand. On a restricted graph the first coordinate determines the point, so rank-nullity gives the graph dimension and the same kernel calculation gives the grade and pole bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1477> Used the triangle inequality to prove equality in both segment bounds. Reused the second length to compute the distance after lazy smoothing and the midpoint loss bound to control displacement.
* <https://github.com/1337isnot1337/bsd-further/pull/1478> Bounded the support at each time by the previous support and the incoming colors. Combined the two width estimates by reserving space for the old dockets, the tests and each task.
* <https://github.com/1337isnot1337/bsd-further/pull/1479> Used uniform convergence on the controlling set to pass a limit through evaluation. Applied it to partial sums and continuous fibers, then proved the product identities by testing continuous functions.
* <https://github.com/1337isnot1337/bsd-further/pull/1480> Lifted a depth bound through the kernel of a central nilpotent operator. Cleared the leading coefficients one at a time without changing the coefficients already cleared.
* <https://github.com/1337isnot1337/bsd-further/pull/1482> Recovered the product of the slopes by interpolation at distinct points. Applied this identity to the address bits so that a single mismatch forces the readout to vanish. OpenAI Codex and Cinna Davis removed an unused simp argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1483> Chose a term of least discriminant exponent to prove nonvanishing at fixed weight. Used the identity substitution to rule out a zero denominator before comparing orders.
* <https://github.com/1337isnot1337/bsd-further/pull/1485> Used the fixed sum of the modes to prove the triangular minor identity. In the quotient by the power of X, each state above the cutoff contributes zero. OpenAI Codex and Cinna Davis updated one conditional rewrite for Lean 4.34.1.
* <https://github.com/1337isnot1337/bsd-further/pull/1486> Counted the inputs reaching each position under the clipped jump. Reused this uniform count for the coordinate average and the boundary charge. OpenAI Codex and Cinna Davis updated one conditional rewrite for Lean 4.34.1.
* <https://github.com/1337isnot1337/bsd-further/pull/1484> Reduced the monic quadratic for the normalized slope to show that it has residue zero. The chord formulas then preserve both coordinates when adding a disk point, including at singular residues.
* <https://github.com/1337isnot1337/bsd-further/pull/1487> Compared bounded naturals by their pins and decoded finite values with the existing high-bit bound. Proved the loop cost by restoring one low bit at each induction step.
* <https://github.com/1337isnot1337/bsd-further/pull/1488> Used the denominator ideal of the test pair to clear both entries with a single generator. Checked saturation at the maximal ideal by canceling a factor of value one at each cut.
* <https://github.com/1337isnot1337/bsd-further/pull/1489> Counted independent columns in GL₂ and used the group order to deduce cell bijectivity from coverage. Used the pigeonhole principle to bound each label fiber by two and split field sums into zero and units. `card_G q` replaces `card_formula` without a `Strings` argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1492> Passed a fixed lower bound on the penalized objective to the limit to identify the constrained optimizer. Removed `sortLe_hard` and `hard_le_PHi`.
* <https://github.com/1337isnot1337/bsd-further/pull/1493> Proved that local lifts agree on refinements and descend to a unique natural family. Applied this both to ordinary presentations and to pairs, retaining the split isomorphism and the extension on generators. OpenAI Codex and Cinna Davis moved `lift_eq_of_id` before twelve unused hypotheses and omitted `[H.PP]` and `[K.PP]` from `over_eq_of_id`. Both proofs are unchanged.
* <https://github.com/1337isnot1337/bsd-further/pull/1494> Removed the `Flux.Embed` module and `Job.Embed` with its `score`, `single` and `by_hcard` helpers. Use `Packing.projection` from `Flux.Packing` and `mono_of_packing` in place of `mono_of_embed`. The packing argument also handles an empty index type.
* <https://github.com/1337isnot1337/bsd-further/pull/1496> Used the unit gamma integral for the flag displacement bound. The join estimate now follows directly from gap subadditivity, and the argument at zero uses only the mean and second moment.
* <https://github.com/1337isnot1337/bsd-further/pull/1497> Changed `fee_approx_seq` to return a sequence in `orbit E` with convergence at every real threshold. Use `(f n).val` for its valuation. Removed `tendsto_fee`.
* <https://github.com/1337isnot1337/bsd-further/pull/1499> Counted positive marks with `used` and `pack_positive` and bounded unused marks by lane deficits. Removed `count`, `win_count`, `count_le` and `tally`. Both arguments now use `Route.sum_marks`.
* <https://github.com/1337isnot1337/bsd-further/pull/1500> Removed the equivalence `strip`. The proof counts kernel preimages by multiplying relative indices and reuses the twelfth-power factorization.
* <https://github.com/1337isnot1337/bsd-further/pull/1501> Moved `prod_active` and `sum_active` from the `Tile` file to `Pattern`. Exchange, transfer and energy now share the reindexing proof for nodes.
* <https://github.com/1337isnot1337/bsd-further/pull/1502> Proved `aim_outside` from the sign of the velocity and retained `aim_mul_soft`. Removed `leg_slope`, `leg_b` and `aim_v`. Used `θ_add` to shift time in `tick_bound`. In `tick`, averaging the two kicks cancels the pulse terms. OpenAI Codex and Cinna Davis replaced three uses of `if_pos` and `if_neg` in `aim_outside` for Lean 4.34.1.
* <https://github.com/1337isnot1337/bsd-further/pull/1503> Approximated profinite integers by arbitrarily large natural numbers to obtain the adelic limits. Used the finitely many conjugates to prove integrality outside a finite set of primes.
* <https://github.com/1337isnot1337/bsd-further/pull/1504> Proved `North.Over.finite_rise` by bounding the inertia orbit by the roots of the minimal polynomial. Its statement is unchanged. Removed `North.dense_via`, `North.injective_loc` and `North.Over.locally_rise`.
* <https://github.com/1337isnot1337/bsd-further/pull/1505> Passed nonnegative integral bounds to weak limits by monotone convergence and simplified the continuity set arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1506> Cleared the trace denominators with a finite product and simplified the residue characteristic and order comparisons.
* <https://github.com/1337isnot1337/bsd-further/pull/1507> Derived both Gaussian Chernoff bounds from the shift inequality. Used square integrability for the analytic continuation and removed `Centered.subgaussian`.
* <https://github.com/1337isnot1337/bsd-further/pull/1508> Chose eligible frames by minimizing a measurable coordinate on a finite set. Paired each return with its inverse to compare volumes and removed `exists_windows`.
* <https://github.com/1337isnot1337/bsd-further/pull/1510> Used rank-nullity induction to bound repeated kernel losses. Added `Arr.map_ker_le_of_square` and used it in the joint injectivity proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1511> Rewrote triangle mean width using the normalized Gaussian integral of the projection range, preserving the formulas for empty, singleton, pair and translated sets. OpenAI Codex and Cinna Davis replaced `haveI` with `have` for Gaussian negation invariance in `twice_width_eq`.
* <https://github.com/1337isnot1337/bsd-further/pull/1512> Inlined the private section recursion and used graph preimages and projections for good subgroups. Removed the public Raw.PP predicate and six related helpers, with Raw.Admits.relation now giving goodness of the graph preimage.
* <https://github.com/1337isnot1337/bsd-further/pull/1513> Proved the fixed point via an inequality on spin excess and equality of comparable regular valuations, then derived symmetry in the target space from tensor inclusion and length. Replaced the two-spot spin_first_spot with a stronger one-spot result and removed seven comparison and restriction helpers.
* <https://github.com/1337isnot1337/bsd-further/pull/1514> Restricted the unpadded action directly to the stable solo section. Moved `soloBand` and `boxBeat` to `Keeps`. The old `band` definition used `a.many Chorus` for the big rack. Removing `AtHome` allowed the repeated action to be dropped too.
* <https://github.com/1337isnot1337/bsd-further/pull/1515> Transports the residue pair basis to the torsion grid and obtains doStrut by restricting the linear equivalence to addition. This replaces strut_span and exists_on_strut. The translation uses sign and phase membership to read the period multiplier directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1516> Extended the variance bound from positive chord times to zero by continuity. Chose points `x n` whose values `u n` decrease to the infimum. The midpoint bound makes the sequence of points Cauchy. Each closed sublevel at `u n` contains the tail starting at `x n` and its limit.
* <https://github.com/1337isnot1337/bsd-further/pull/1517> Unifies hyperreal and residue cone bounds through the maximal ratio for a positive adjusted denominator. When the denominator vanishes the numerator vanishes too. Nonzero total and positive mass supply a witness, and summator excess bounds the remaining half.
* <https://github.com/1337isnot1337/bsd-further/pull/1520> Substituting the next power of x handles the logarithmic moment even at exponent zero. Rescaling the truncated ramp gives the unit ramp identity. The endpoint at zero is included. OpenAI Codex and Cinna Davis removed the redundant `max_eq_left` argument from `simp` in `ramp`.
* <https://github.com/1337isnot1337/bsd-further/pull/1521> A lift with minimal leading symbol retains its p-multiple after the cancelling correction. The new graded lexicographic key and strict-degree palette replace the old helper types, and the separate row lemma is removed. The lifting and flare conclusions remain. OpenAI Codex and Cinna Davis changed `letI` to `let` for the `Nonempty P` witness in `minimal_leading_symbol`.
* <https://github.com/1337isnot1337/bsd-further/pull/1519> For forms supported and positive definite on their respective coordinate sets, proved that the sum is positive definite on a set exactly when the union of the supports contains it. The converse for individual summands assumes disjoint supports. The restriction lemmas and span wrapper keep their signatures. To use `On.restr_eq_zero` or `On.restr_add_right`, import `OAI.NumberTheory.BSD.RADCOM.HMat.Support` directly. OpenAI Codex and Cinna Davis replaced `if_pos hi` with `ite_eq_left hi` in `PosDefOn.quad_pos_of_entry`.
* <https://github.com/1337isnot1337/bsd-further/pull/1522> Clearing denominators gives divisibility of the slanted prime multiplicities, including exponent zero. Grouping normalized factors replaces the Cavity witnesses. Fine.fleck retains its conclusion and uses the new origin_fleck premise. OpenAI Codex and Cinna Davis changed `letI` to `let` for the local `StrongNormalizationMonoid` in `splitter`.
* <https://github.com/1337isnot1337/bsd-further/pull/1523> Exchange the kernel sums once. Empty support makes all pairs agree so the sum is constant. On a nonempty support a constant control label selects one kernel at each site, preserving the shared restriction identity.
* <https://github.com/1337isnot1337/bsd-further/pull/1524> Moved the two-frame coordinate identity to `Chord`. For orthogonal frames `g` and `h`, `trace_cross` expresses the trace of `A * B` as the entrywise pairing of `g A h⁻¹` and `g Bᵀ h⁻¹`.
* <https://github.com/1337isnot1337/bsd-further/pull/1525> Pulled a product test back along the diagonal to bound the charge of a union. The triangle inequality gives the reverse bound for guards on complementary regions.
* <https://github.com/1337isnot1337/bsd-further/pull/1526> Used the permutation group of a finite Galois orbit to find a common period for all automorphisms at a point. Split off the prime-to-p part. Used compactness to realize compatible tame values under a decreasing sequence of closed conditions.
* <https://github.com/1337isnot1337/bsd-further/pull/1527> Split the determinant at degree `t`. Natural number subtraction makes the reversed suffix empty when `t` exceeds the reciprocal degree.
* <https://github.com/1337isnot1337/bsd-further/pull/1528> Scaled the price gap once and rounded using adjacent powers of a positive base. Bounded the number of mask products by grouping words by their letter counts.
* <https://github.com/1337isnot1337/bsd-further/pull/1530> Commutes the two inputs to reuse the left-hand polynomial certificate rules. Checking Key.split, Vec.step and splitLeft shows that the swap changes a strict right case into a left case. Equal split bits are handled separately, so the recursive calls cannot alternate between the two orders.
* <https://github.com/1337isnot1337/bsd-further/pull/1531> Uses comparability modulo the lower layer to normalize one summand. Quotienting by the generator gives the same image for both layers. The kernel on the lower layer comes from the two generators of the annihilator, preserving the finite generation equivalence.
* <https://github.com/1337isnot1337/bsd-further/pull/1532> Chooses one point above each rational x-coordinate and adds infinity. Inclusion-exclusion for this set and its negative counts the points fixed or negated by Frobenius, including their overlap at the points equal to their own negatives.
* <https://github.com/1337isnot1337/bsd-further/pull/1533> Compares reciprocal secant slopes with the slope between 1 and 2 using the derivative of a weighted Gaussian. This gives monotonicity of the theta defect, including at 2. A direct exponential bound controls the tail.
* <https://github.com/1337isnot1337/bsd-further/pull/1535> Proved that an inertia-fixed vector lies in `Alt` by induction on the power of the Hecke deviation that kills it. This replaces two preimage constructions.
* <https://github.com/1337isnot1337/bsd-further/pull/1538> Used a geometric sum of matrix powers to prove the trace sum for nonidentity elements of finite order in SL₂. The trace sum and the period-three and period-five formulas now hold over any field of characteristic zero.
* <https://github.com/1337isnot1337/bsd-further/pull/1539> Counted the lifts of an embedding by the degree of the cyclic extension. Composing one lift with powers of the generator gives every lift, replacing the trace and linear independence argument. OpenAI Codex and Cinna Davis changed four local algebra declarations from `letI` to `let`.
* <https://github.com/1337isnot1337/bsd-further/pull/1541> Identified the Hartley conjugate with `pushZ (k.table A)` by its action on integer coordinate vectors. `ruler_back` now gives this equality directly, so callers no longer need a separate uniqueness proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1542> Split the quaternionic row projector along nested row spaces. Used rank additivity to determine the size of the tangent frames.
* <https://github.com/1337isnot1337/bsd-further/pull/1543> Characterized inclusion in the graph of `f` by the equation `f ⊚ p = q` for the two projections of an arrow. Under inclusion, `p` preserves the kernel and is epic exactly when the image is the entire graph.
* <https://github.com/1337isnot1337/bsd-further/pull/1546> Matched the value at the origin to write a normal codeword of degree at least three as `x g + s h`. Applied this decomposition twice to construct the generator and used one secant difference identity for both equal and distinct x-coordinates.
* <https://github.com/1337isnot1337/bsd-further/pull/1550> Recovered equal digits by reducing the two codes modulo the base. Cancelled the digit and the positive base to compare their tails. The check rejects mass equal to the base.
* <https://github.com/1337isnot1337/bsd-further/pull/1551> Expressed local tensor bounds as bounds on the tariff norm or mass. A maximum over the places gives one bound without an integrality hypothesis. Setting all scores to zero gives the tensor product mass formula.
* <https://github.com/1337isnot1337/bsd-further/pull/1552> Preserved compact containment in separator interpolation. Continuous exhaustion and dominated convergence retain the strict integral inequality. Compact containment gives a common margin for height and displacement.
* <https://github.com/1337isnot1337/bsd-further/pull/1553> Used the chords on either side of twice the argument to prove proportionality directly. For rotations, chose the next power of two above both the size and the rounded cost threshold.
* <https://github.com/1337isnot1337/bsd-further/pull/1554> Used agreement on a test cut to identify images on every subcut. The cover and rank calculations use the same identity. Adding the two box projections gives the join.
* <https://github.com/1337isnot1337/bsd-further/pull/1555> Chose an embedding where a nonzero algebraic integer has norm at least one. Finiteness of the conjugate series gives a uniform bound. Separating the endpoints in a product of power series gives one coefficient congruence for both applications.
* <https://github.com/1337isnot1337/bsd-further/pull/1556> Compared secant slopes along the line from one flow to another. The upper bound leaves a fixed error, which vanishes on dividing by the number of steps and passing to the limit.
* <https://github.com/1337isnot1337/bsd-further/pull/1557> Reflected one vector onto another of the same norm across the perpendicular bisector. Took the right limit of an affine upper bound to prove the ray estimate without assuming continuity of the bounded function.
* <https://github.com/1337isnot1337/bsd-further/pull/1558> Cancelled the phase in the weight-one kernel before integrating its radial part. For uniqueness, an upper unipotent matrix with entry `√(r − 2)` gives a continuous section for `r ≥ 2`.
* <https://github.com/1337isnot1337/bsd-further/pull/1559> Multiplied the quadratic relation on the right to advance the Adams coefficients in one induction. Projecting at the end gives the correction term in the Iwahori cocenter.
* <https://github.com/1337isnot1337/bsd-further/pull/1560> Took the infimum of the reachable deficits at a fixed total budget. A full update near that infimum would cross it, so the next update must clip the deficit.
* <https://github.com/1337isnot1337/bsd-further/pull/1561> Computed each normalized finite absolute value from the multiplicity of a prime ideal in a principal ideal. Applied the formula to the residue characteristic and omitted unit factors from the embedding product.
* <https://github.com/1337isnot1337/bsd-further/pull/1562> Paired the difference tensor with the reading line at 1 and −1. The midpoint inequality gives length monotonicity directly, eliminating the graded entropy and defect arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1563> Removed one pole at a time by induction on its multiplicity. The same induction gives the monomial basis for a single pole, the simple-pole expansion and the translation law.
* <https://github.com/1337isnot1337/bsd-further/pull/1564> Built the tensor power recoding by adjoining one copy at a time. Its object map now gives the register power directly. OpenAI Codex and Cinna Davis updated the successor and unit cases in `Casting.Grading` for this recoding.
* <https://github.com/1337isnot1337/bsd-further/pull/1565> Used integrality to bound the rounding defect of a sum by one. The defect vanishes wherever the first summand is zero, so it inherits that summand’s row bound. OpenAI Codex and Cinna Davis used `ite_eq_right` in the nonzero case of `weight_le`.
* <https://github.com/1337isnot1337/bsd-further/pull/1566> Subtracted one from the register depth below rate one. The corrected capacity obeys the same step bound at all rates, and restoring one row at the end gives the original estimate. Cinna Davis adjusted operator spacing on four lines. OpenAI Codex and Cinna Davis updated both conditional rewrites in `capacity_step`.
* <https://github.com/1337isnot1337/bsd-further/pull/1567> Used maximality to show that a pole persists under every power of the denominator, contradicting geometric decay. Checked integrality of the sum directly by the ultrametric inequality.
* <https://github.com/1337isnot1337/bsd-further/pull/1568> Reindexed a derivation while allowing extra free inputs and spare budget. Identity reindexing then gives both monotonicity rules.
* <https://github.com/1337isnot1337/bsd-further/pull/1569> Used equality of trace widths to propagate both endpoints of a sticky band. Finite suprema and infima give the intersection bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1570> Recovered the diagonal entries from two traces and the ordered products of off-diagonal entries from the failure of multiplicativity. Both representation arguments now share this calculation.
* <https://github.com/1337isnot1337/bsd-further/pull/1571> Deduced that both factors are nonzero from their product, so each logarithm rule needs just one positivity proof. Used Mathlib to divide out the largest power of each generator.
* <https://github.com/1337isnot1337/bsd-further/pull/1572> Wrote each weighted digit as the difference of successive weighted remainders. The sum telescopes in both applications. The integer bound kills the last quotient in the binary expansion, and nilpotence kills the last power in the lift.
* <https://github.com/1337isnot1337/bsd-further/pull/1573> Linked the two endpoint normalizations in `wt` by proving equality of the normal forms. The recursive search keeps its node count and restores the cache so temporary failures cannot block a later goal.
* <https://github.com/1337isnot1337/bsd-further/pull/1574> Bounded the mean absolute error in each bin by the error at one threshold. Convergence along these thresholds gives the integral limit. Used Mathlib’s quadratic Taylor expansion for the exponential estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1575> Derived the symmetric-power trace recurrence one diagonal entry at a time. For the twisted trace, the last factor maps each basis vector into the weight line, where the other factors act by scalars.
* <https://github.com/1337isnot1337/bsd-further/pull/1576> Required splitting only for lattice cuts, since intersection distributes over unions of events. Proved meet closure by enlarging the two right components to a common bound and applying modularity. OpenAI Codex and Cinna Davis removed the unused measurable space hypothesis from `restrict_sup`.
* <https://github.com/1337isnot1337/bsd-further/pull/1577> Subtracted the remaining jumps to get a function with no jumps and a known right tail. Constructed the payment map by extending the partial linear map defined by the cutoff graph. The weighted jumps telescope to give the translation law.
* <https://github.com/1337isnot1337/bsd-further/pull/1578> Applied the scalar Chernoff inequality for a centered Gaussian, then used an upper bound on its variance to obtain the optimized tail estimate. Closure under addition gives exponential integrability even for dependent variables.
* <https://github.com/1337isnot1337/bsd-further/pull/1579> Used the probe cardinality bound to reconstruct the vertical cocycle. Evaluated the horizontal rows directly and used the cup-cap identity for the minus sign.
* <https://github.com/1337isnot1337/bsd-further/pull/1580> Ordered the horizontal cuts and split off the least cut first. Each new cut needs one more spectral piece, so n cuts use n + 1 pieces.
* <https://github.com/1337isnot1337/bsd-further/pull/1581> Determined each bare cocycle by its sum over Frobenius translates of tame representatives. For the tile argument, minimized the number of marks and used equal mass to rule out any padding.
* <https://github.com/1337isnot1337/bsd-further/pull/1582> Applied Cauchy’s second derivative estimate to a logarithmic primitive. The mean value inequality on the inner disk then gives the same Lipschitz bound for the logarithmic derivative.
* <https://github.com/1337isnot1337/bsd-further/pull/1583> Applied Cauchy–Schwarz to each matrix row. The Euclidean norm of the row norms is the Frobenius norm. Harp now imports the trace identity directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1584> Minimized the squared distance to the target plus a common error in the squared bounds. If one bound fails at the target, a short move toward that site lowers the objective.
* <https://github.com/1337isnot1337/bsd-further/pull/1585> Replaced the infimum argument by induction on the excess row height. Each radix reduction lowers the bound by one and preserves the congruence class.
* <https://github.com/1337isnot1337/bsd-further/pull/1586> Passed to the directed set of finite joins, which has the same supremum as the original set. The interval now inherits its lattice operations from the subtype. OpenAI Codex and Cinna Davis used `have` for the two local instances on the join closure.
* <https://github.com/1337isnot1337/bsd-further/pull/1587> Used the same endpoint identity in both prime window limits. Raising the upper endpoint to the lower one preserves an empty window.

#### Kyle Reagle (kdreagle)

* <https://github.com/1337isnot1337/bsd-further/pull/1544> Chose the descent depth first, then the number of boosts needed to offset the factor `202 ^ n`. One positive bound on communication and input shear cost works for every pack.
* <https://github.com/1337isnot1337/bsd-further/pull/1548> Constructed each block from the scales and rows chosen for earlier blocks. Agreement on this initial segment preserves the rate conditions. Finite intersections then supply the completed choices.

#### OpenAI Codex and Cinna Davis (1337isnot1337)

* <https://github.com/1337isnot1337/bsd-further/pull/1619> Checked the numeric part of each trop certificate independently of its environment and retained the original variable in larger proof terms.

### 60 pull requests merged through 58b8ae11

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1588> Compared the fee of a graph with that of its source by restricting the reduced domain at each prime. This gives the change in the pole when the lattices shrink.
* <https://github.com/1337isnot1337/bsd-further/pull/1589> Scaled the span of 1 and the sampled ratio by the denominator. This recovers both sections of the pencil with the same nowhere-zero multiplier.
* <https://github.com/1337isnot1337/bsd-further/pull/1590> Counted tokens, joints and trades by taking preimages under their injective ticket maps. Auxiliary slots disappear when taking the preimage.
* <https://github.com/1337isnot1337/bsd-further/pull/1591> Proved once that a menu price attained under finite unions comes from a singleton. Grouped uses of the supply into blocks to rescale the asymptotic span.
* <https://github.com/1337isnot1337/bsd-further/pull/1592> Extracted a permutation of nonzero entries from a nonzero determinant. The gluing argument uses it to match the two colors, and the shell argument uses it to compare the ordered indices.
* <https://github.com/1337isnot1337/bsd-further/pull/1593> Counted bad rows by the offset from the least admissible entry at a largest coordinate of a short vector. The dot product bound limits that offset.
* <https://github.com/1337isnot1337/bsd-further/pull/1594> Used density of finite products in a compact group to extend closed predicates from the generators. For triviality of a continuous representation on inertia, the closed kernel suffices.
* <https://github.com/1337isnot1337/bsd-further/pull/1595> Chose one generator that bounds the mass-weighted fee at every threshold and every reachable valuation. The same bound gives the defect estimate and integrability.
* <https://github.com/1337isnot1337/bsd-further/pull/1596> Cleared denominators over the original number field to prove local integrality of the zero class. The fraction formula now works at every nonzero level. Only the horizontal valuation step still needs roots of unity.
* <https://github.com/1337isnot1337/bsd-further/pull/1597> Obtained the product law for tagged channels by swapping the tag and second output after applying the Gibbs product law. Took the maximum error directly over the nonempty cutoff set.
* <https://github.com/1337isnot1337/bsd-further/pull/1598> Averaged a chord bound at an arbitrary starting point. Continuity extends the bound to the infimum of the penalized costs, avoiding an approximate minimizer in the Jensen estimate. Cinna Davis and OpenAI Codex replaced a local instance with a local proof of nonemptiness.
* <https://github.com/1337isnot1337/bsd-further/pull/1599> Placed the tuple of vertices in the convex hull of the comparison tuples by testing support functions. Applied the convex maximum principle to their prices.
* <https://github.com/1337isnot1337/bsd-further/pull/1600> Used one projection lemma to add the linear image of a polyhedral cone in both the hull and price arguments. Normalized a violated inequality to recover a linear lower bound. Cinna Davis and OpenAI Codex removed an unused rule from the projection proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1601> Defined the experiment and mask on the joint observation of the spectator and the sum, then pulled both back to the original space. Recovered the target from the source by cancellation.
* <https://github.com/1337isnot1337/bsd-further/pull/1602> Counted the first column of a triangular map before taking the rank of the second modulo its image. Bounded the product of the two residual lengths below by the squared deficit to simplify the boost estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1603> Proved that multiplication by a mapped tensor scales the extension by its original price. Evaluating at the unit recovers the price even for the zero tensor.
* <https://github.com/1337isnot1337/bsd-further/pull/1604> Used one injective encoding for the input rows and the candidate permutation. Split the calls with Fin.append and checked that each table fixes the input to the next step.
* <https://github.com/1337isnot1337/bsd-further/pull/1605> Proved lattice injectivity from a complex embedding and its conjugate. Periodized the translated Gaussian and cancelled its phase to recover both coefficient identities.
* <https://github.com/1337isnot1337/bsd-further/pull/1606> Represented the relation between the two quotients by a submodule of the product. Cut the comparison chain at the last layer and applied the resulting weight inequality in both directions.
* <https://github.com/1337isnot1337/bsd-further/pull/1607> Reduced containment of Alt to its generating differences. The proofs for Low now use the kernel of the downstream map after each translate.
* <https://github.com/1337isnot1337/bsd-further/pull/1608> Cropped both strings at their first difference to reduce the required prefix from 2t to t. Excluding the p-symbol before counting the three remaining letters lowered the lift bound from 16k to 12k.
* <https://github.com/1337isnot1337/bsd-further/pull/1609> Used maximal additive submonoids to extend tropical prices and natural multiples to repeat a price assignment. Cinna Davis and OpenAI Codex removed an unused rewrite and an unused assumption from the separation argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1610> Computed the Laplace transform of the weighted prime sum by translating a single exponential and used its linear lower bound to control slow decrease.
* <https://github.com/1337isnot1337/bsd-further/pull/1611> Proved both Iwahori escape bounds by minimizing the upper-right entry on a compact fiber of the twisted trace and determinant. The resulting triangular representative gives the same estimate for both parts of the Hecke operator.
* <https://github.com/1337isnot1337/bsd-further/pull/1612> Recovered the weighted hemisphere integrals as limits of differences of triangle integrals. Used the chart on the open hemisphere to transport equality of the weighted measures.
* <https://github.com/1337isnot1337/bsd-further/pull/1613> Proved multiplication of convergent Laurent series by rescaling and grouping the absolutely convergent product by exponent. Inverted the analytic factor at zero separately from the power of the variable.
* <https://github.com/1337isnot1337/bsd-further/pull/1614> Used the grid avoidance lemma to choose a point for two shifts and degree induction to interpolate a section at one point. Factored the first section in the pencil argument and matched the target at each zero before dividing out its factor.
* <https://github.com/1337isnot1337/bsd-further/pull/1615> Used joint midpoint comparison for the reverse bound in the tensor box identity. Shared the zero-drift calculation between tensor products of centers and the distance formula.
* <https://github.com/1337isnot1337/bsd-further/pull/1616> Read the first entries on each fiber as Mahler coefficients and interpolated the product on arbitrary vectors. Used the same restriction to prove composition and selected the first block with rows and columns of the identity. Cinna Davis and OpenAI Codex updated two lemmas about conditional expressions in the interpolation proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1617> Factored labels that agree on each coordinate fiber through the site coordinates. Derived the shared price formula by taking limits of the floor and ceiling bounds for repeated copies.
* <https://github.com/1337isnot1337/bsd-further/pull/1618> Used the subgroup coordinate to distinguish elements within each coset. Applied it both to the bound on fiber sizes and to the encoding by one socle element per active label.
* <https://github.com/1337isnot1337/bsd-further/pull/1621> Lifted a depth-one inverse approximation `b` by replacing `g` with `b + (1 - f * b) * g`. Each step multiplies the error by an element of depth one and increases the degree bound by at most `d + e`.
* <https://github.com/1337isnot1337/bsd-further/pull/1622> Chose the Newton matrices from the gap and route, which are constant on each rail fiber. Reindexing the three matrices gives the factorization, both support bounds and the scaled right inverse on the fiber. Cinna Davis and OpenAI Codex removed two unused instances from the bound on a rail entry.
* <https://github.com/1337isnot1337/bsd-further/pull/1623> Proved that the Cauchy denominator is nonzero on the boundary circle for each interior point. Inverting it as a unit gives the analytic kernel for the q-Pochhammer product.
* <https://github.com/1337isnot1337/bsd-further/pull/1624> Identified the intersection of the red and blue pulls with a single preimage of their joint kernel. Applied rank-nullity to bound the part reached by the image.
* <https://github.com/1337isnot1337/bsd-further/pull/1625> Lifted two global families to moderate internal representatives. Passing the result back through the residue map now handles addition, subtraction, multiplication, minimum and maximum. Powers use the corresponding residue identity.
* <https://github.com/1337isnot1337/bsd-further/pull/1626> Described the kernel of reduction by coordinatewise divisibility. Transported the resulting witness back through the additive equivalence and used the integer bound on centered representatives for the real estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1627> Used a Bézout identity to bound the valuation of an integer coprime to the prime. Applied induction to bound the square of the digit sum and transferred that bound to the factorial defect.
* <https://github.com/1337isnot1337/bsd-further/pull/1628> Used the bounds `t < r` and `X ≤ P` to prove that `r` and `P` tend to infinity and to compare powers of `P` with `exp P`.
* <https://github.com/1337isnot1337/bsd-further/pull/1629> Subtracted the rational representatives for all selected primes at once in the product formula for characters. Restricted each trace to the embeddings above its place and used triangular decomposition to rotate a complex row.
* <https://github.com/1337isnot1337/bsd-further/pull/1630> Used `Close.trim` to add the certificate discount to the logarithmic error before taking a linear lower bound on activation mass. Bounded the radius by the same coordinate estimate throughout.
* <https://github.com/1337isnot1337/bsd-further/pull/1631> Completed the square in the shear parameter to bound the horizontal cone. Strict slack lets the proof choose a nonzero shear even when the square vanishes at zero. Cinna Davis and OpenAI Codex corrected the spacing around exponents.
* <https://github.com/1337isnot1337/bsd-further/pull/1632> Derived the bound on the norm of the unit from the power law. A spectrum model and its completion no longer need a separate proof of this bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1634> Proved reachability by showing that each generator is a period. Used the zero directions of the nonnegative Gram form to prove the cube and twist identities.
* <https://github.com/1337isnot1337/bsd-further/pull/1635> Used one bound on the step size to prove the soft threshold update and the signed margin for both signs and all lower thresholds.
* <https://github.com/1337isnot1337/bsd-further/pull/1636> Separated the carry and borrow identities for the low bits. The high digits determine whether subtraction truncates to zero. Cinna Davis and OpenAI Codex removed an unused simplification rule and simplified a conditional in the evaluation proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1637> Projected onto the target cell before expanding the shape map. The coordinate formula now sums only over the fiber of that cell.
* <https://github.com/1337isnot1337/bsd-further/pull/1638> Used the modular identity for submodules to isolate the common class. Saturation permits cancellation of the second parameter before applying Nakayama’s lemma.
* <https://github.com/1337isnot1337/bsd-further/pull/1641> Used the kernel of left multiplication to describe intersections and sums of principal right ideals. Rank-nullity now applies directly to the intersection with a kernel. Cinna Davis and OpenAI Codex updated the set membership lemma in the proof about sums of kernels.
* <https://github.com/1337isnot1337/bsd-further/pull/1642> Proved the integral identity by translating the first coordinate on the compact support. The argument uses the local change of variables only where it is continuous. Cinna Davis and OpenAI Codex restricted the assumptions of local compactness and second countability to the later argument that uses them.
* <https://github.com/1337isnot1337/bsd-further/pull/1644> Proved that the lifted Witt action respects scalar multiplication on each ghost component. Reused the identity on sequences to identify the action.
* <https://github.com/1337isnot1337/bsd-further/pull/1646> Proved the relation on trilinear forms from matching triples of slices and used the same argument for each of the three coordinates.
* <https://github.com/1337isnot1337/bsd-further/pull/1647> Maximized the set of isolated rows in a graded Hermitian form. An off-diagonal entry between remaining rows would enlarge that set. The proof keeps the normalization at odd primes.
* <https://github.com/1337isnot1337/bsd-further/pull/1648> Used the same basis exchange to maximize the sum of column weights with or without a determinant value. Computed the dimension in the selected coordinates and applied graph stability directly. Cinna Davis and OpenAI Codex updated the set membership lemma in the graph dimension calculation.
* <https://github.com/1337isnot1337/bsd-further/pull/1649> Defined bins by periodicity and used a transversal to split the doubled grid. A tangent bound for the logarithm gives both the coordinate sum and the depth estimate.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1620> Removed two direct imports. The horizontal core proof still reaches `WidthRank` through `Kit` and `FrameProof`, and the pencil cover still reaches `Steps` through `Basic` and `Domain`.
* <https://github.com/1337isnot1337/bsd-further/pull/1633> Removed the redundant imports of `InputProof` and `Unary.Cover` from the renewal and axis arguments.
* <https://github.com/1337isnot1337/bsd-further/pull/1639> Removed two unused lemmas about swapping a spot and taking a limit of pairs. The bound on the swapped spot and the order inequalities for pairs remain available.
* <https://github.com/1337isnot1337/bsd-further/pull/1643> Removed an unused bound on the diagonal of a union and a squared-size formula that follows by squaring the formula for the size of a reading.
* <https://github.com/1337isnot1337/bsd-further/pull/1645> Removed two unused results. One identified a projection with its pseudoinverse. The other bounded the norm of a rational number at all sufficiently large primes.

### 27 pull requests merged through 61058e6c

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1651> Removed the imports of `Gets.Sum` in `Print.Center` and `Width.Basic` in `TPM.Board`. The proofs and the imports visible to their callers stay the same.
* <https://github.com/1337isnot1337/bsd-further/pull/1662> Removed the two direct imports of `C04.Packet.API` from `C04.Join.ConstructionProof` and `C06.Transfer.Chorus`.
* <https://github.com/1337isnot1337/bsd-further/pull/1674> Removed two redundant imports of `T.Basic.Norm`. The module remains available to `Print.Cut` through `Stamp.Normalization` and `Stamp.Banner`, and to `Stamp.Shorten` through `Stamp.TicketBid`.

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1650> Removed 21 unused declarations, including the old reading bound, tensor projection and positive-definiteness lemmas for disjoint sums. OpenAI Codex and Cinna Davis reconciled the overlapping deletions, restored an upstream notice and removed a reference to the deleted `Nominal` definition.
* <https://github.com/1337isnot1337/bsd-further/pull/1676> Shared the namespace and variable declarations across six market modules. In Kit.low, one eventual bound on the finite set of read depths now handles every occurrence in the multiset, including repeated reads.

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1652> Found the singular point over the original perfect field. When 2 is invertible, a repeated linear factor of the cubic gives its coordinates. In characteristic 2, square roots give the point and, when `c₄ = 0`, the double tangent.
* <https://github.com/1337isnot1337/bsd-further/pull/1653> Derived `Diff.holds` from a comparison of endpoints. Products and squares now use the same link, and `log2Bounds` puts both endpoints in normal form at once.
* <https://github.com/1337isnot1337/bsd-further/pull/1654> Summed the minimax weights for each task after mapping comparisons to rival colors. The balance proof now adds the spending equations up to the chosen time, so the intermediate stocks cancel.
* <https://github.com/1337isnot1337/bsd-further/pull/1655> Defined the chord by multiplying the initial matrix by the relative exponential. Opposite shears give the two endpoints of the binary midpoint construction.
* <https://github.com/1337isnot1337/bsd-further/pull/1656> Eliminated `p` between the shift equations. The exponents decrease strictly, so the remaining factor is a unit. Raising the resulting containments to powers gives the rectangle bounds.
* <https://github.com/1337isnot1337/bsd-further/pull/1657> Compared the scores on the first marginal cells. Choosing the permutation from the selector word keeps the choices consistent across sites and avoids grouping the tensor powers by selector counts.
* <https://github.com/1337isnot1337/bsd-further/pull/1658> Characterized when normalization keeps the proposed roof. The sum and tensor proofs use `Solution.roof_iff` to reduce the bundle case to the same compatibility condition.
* <https://github.com/1337isnot1337/bsd-further/pull/1659> Extended a Lipschitz assignment uniquely from a dense parametrization. The bound forces equal values on each fibre. The tensor proof adds the two separate distance bounds to get constant 2. OpenAI Codex and Cinna Davis adjusted the local instance declaration.
* <https://github.com/1337isnot1337/bsd-further/pull/1660> Wrote the integral of the gap as a difference of shortfalls. This gives the unit interval estimate and the clipping identity. The final bound uses `min u 1` to combine the two estimates.
* <https://github.com/1337isnot1337/bsd-further/pull/1661> Mapped a split tangent polynomial through the inverse field isomorphism to recover splitting over the original field. Invariance of point counts then gives the reduction pair.
* <https://github.com/1337isnot1337/bsd-further/pull/1663> Bounded all the mixed kernels by one finite sum of weighted clipping errors. Its convergence gives a common clipping threshold. Evaluating the joint characteristic function at `(0, t)` gives the second Gaussian marginal directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1664> Inducted on the remaining grid points, cancelling the right limit of the first jump against the sum of the others. A linear left inverse on the graph of the stabilized values recovers the payment.
* <https://github.com/1337isnot1337/bsd-further/pull/1665> Chose the trim factor as `1 - q / d` in dimension `d`. Bernoulli’s inequality bounds the total volume loss by `q`. The same inequality bounds the loss from two factors per mutable axis and one from the row supply by `25q`.
* <https://github.com/1337isnot1337/bsd-further/pull/1666> Extended an injection to a permutation, giving zero weight to columns outside the route. The least moved column and its preimage give the strict case of the rearrangement inequality. Fixing the unmarked columns in the determinant expansion leaves the diagonal as the unique leading term. OpenAI Codex and Cinna Davis replaced the deprecated `if_neg` rewrite with `ite_eq_right`.
* <https://github.com/1337isnot1337/bsd-further/pull/1667> Used the same sign reversal for a coefficient of -1 and a sum of -t. Bounded a rational in ℚ before casting the inequality into the ambient ordered field.
* <https://github.com/1337isnot1337/bsd-further/pull/1668> Used the lower bound one on a denominator outside the prime to remove the nonarchimedean hypothesis. Split the product formula over complementary sets of places and proved finite support for the powered factors.
* <https://github.com/1337isnot1337/bsd-further/pull/1669> Extended the second projection using a cone on first coordinates. Translated a chosen site to zero so the support function gives the width bound directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1670> Summed the positive parts of mass differences to prove the total variation bounds pointwise. Translation preserves the Gibbs partition sum, so comparing the two centers needs only one cost estimate and one tail bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1671> Factored a deep Witt vector modulo a power of the prime using one Teichmüller scalar. The ultrametric inequality then gives the norm bound, and the same factorization proves the mapping and reduction lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/1672> Proved the scaling law by pulling back a tensor with a scalar on a singleton and scaling back by the inverse. A constant pullback detects zero, and finite sums and products combine the fiber conditions for tensor pushforwards.
* <https://github.com/1337isnot1337/bsd-further/pull/1673> Refined a sector by induction on the number of distinct faces cutting it. A failed facing condition provides a face lost by both children. Negation follows by applying the negative identity homomorphism.
* <https://github.com/1337isnot1337/bsd-further/pull/1675> Proved cone generation by summing cut indicators at the right endpoints of a subdivision. Each step traps the sum between the capped flag and its downward translate. The distance to the translate tends to zero with the mesh.

### 26 pull requests merged through dd1313ad

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1678> Shared the declaration contexts in ten more market modules. The separation argument now works directly with pairs whose images differ and builds a finite family that distinguishes every such pair.
* <https://github.com/1337isnot1337/bsd-further/pull/1681> Derived the sum of objects in an ultraproduct from the source of the first projection. The descent proof constructs its epimorphism directly, and the two existence arguments now share the same bound on representatives. OpenAI Codex and Cinna Davis updated the rewrite for the chosen arrow to use `dite_eq_left`.
* <https://github.com/1337isnot1337/bsd-further/pull/1687> Proved the center addition and multiplication laws directly on representatives. Simplified the Fubini, map, stack and link arguments and narrowed the scope of section variables across sixteen ultraproduct modules.
* <https://github.com/1337isnot1337/bsd-further/pull/1693> Combined the proofs that lifting arrows preserves composition and the other coherent operations. Injectivity on the finite index set now gives surjectivity of the predecessor map, and a shared formula for the view of a pair covers both maps and diagonals.
* <https://github.com/1337isnot1337/bsd-further/pull/1703> Simplified coproduct, lift and order arguments and shared their section variables. The band estimates now use the limit inequalities directly.

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1679> Identified the points killed by a nonzero natural number n on a product of unit circles with one residue modulo n per coordinate. The two grid constructions use this equivalence, and the map between their coordinates preserves distance.
* <https://github.com/1337isnot1337/bsd-further/pull/1680> Packed intervals by adding an offset to each partial sum. An offset of zero handles the ordinary packing, and an offset of x leaves the initial interval of length x free for the extra index.
* <https://github.com/1337isnot1337/bsd-further/pull/1682> Localized the product ring at a maximal ideal containing the eventually nonunit families. A unit coordinate in each denominator makes constants injective, and the affine density argument now uses a common denominator. OpenAI Codex and Cinna Davis updated the two conditional rewrites in the proof of `grid_pi_limit`.
* <https://github.com/1337isnot1337/bsd-further/pull/1683> Proved the one-sided bound for sums from the sign of the difference. Ordinary, approximate and valuation equality now follow by applying the corresponding bound in both directions.
* <https://github.com/1337isnot1337/bsd-further/pull/1684> Constructed midpoints by folding a finite set of score differences to zero. Comparing the score of the meet with the score of the first flag now recovers the order directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1685> Removed the lower-bound assumption from minimization of a continuous submodular cost on a rank lattice interval. Minimal cuts in closed sublevel sets provide a directed family whose supremum minimizes the cost.
* <https://github.com/1337isnot1337/bsd-further/pull/1686> Let `Trans.trans` infer the intermediate object for the well-typedness tactic. The tactic reads the remaining bound from the second premise, including when a membership hypothesis refers to the underlying carrier of a cut.
* <https://github.com/1337isnot1337/bsd-further/pull/1690> Used the quadratic algebra lift to evaluate the affine coordinates and the odd degree of the cubic to rule out a nontrivial zero of the norm. One coefficient formula now gives both the expansion and linear independence of the chart monomials. OpenAI Codex and Cinna Davis updated the conditional rewrite for coefficients above the pole bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1691> Counted fixed signals by observing that all coordinates outside the chosen color vanish. The coordinates on that color are free.
* <https://github.com/1337isnot1337/bsd-further/pull/1692> Kept each fine bin that contains the clipped label and collapsed the others to zero width. At positive rate, the slope bounds force a nonzero box to meet the fence. The same argument locates the output bin relative to the barycenter. OpenAI Codex and Cinna Davis updated four conditional rewrites in the interval and box proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/1694> Used equality of the path Gram entries to prove that every finite sum has the same norm for both evaluations. A linear right inverse chooses the coefficients. Subtracting two choices gives norm zero, so the resulting isometry sends each path to its counterpart.
* <https://github.com/1337isnot1337/bsd-further/pull/1696> Proved the four-letter identity directly on the vector. The 18 terms combine into multiples of 13 Plücker relations that annihilate it. The Gram reading now compares the two edges through a common fresh family.
* <https://github.com/1337isnot1337/bsd-further/pull/1697> Extended positivity to nearby radial fibers at depth zero and used radial invariance to reach arbitrary depths. Continuous induction now carries the maximum on a ray back to its endpoint.
* <https://github.com/1337isnot1337/bsd-further/pull/1698> Used continuity at zero to choose a small step and the triangle inequality to bound pulses of either sign in the proof of `aim_step`.
* <https://github.com/1337isnot1337/bsd-further/pull/1699> Reindexed the product to put the vanishing line first, so the left factor argument suffices for the whole product. The Künneth proof now distributes base change over both tensor factors.
* <https://github.com/1337isnot1337/bsd-further/pull/1701> Identified the condition on negative cells with forward support. A static projection is unchanged at every positive cutoff, so truncating both factors at half the lower endpoint keeps their product below the band.
* <https://github.com/1337isnot1337/bsd-further/pull/1702> Compared each penalized minimum with the least hard optimizer on the upper interval. The gap decreases to zero there, and the same slope estimate proves both pinning bounds.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1688> Removed the redundant Cat.Length.Product import from the calibration argument in C07 and the web construction in C08.
* <https://github.com/1337isnot1337/bsd-further/pull/1689> Removed the redundant HMat.Positive import from the C10 variance template and AR.ProductProof from the Hecke–Weil replication argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1700> Removed the redundant Slope.Optimizer import from C03.Slope.BundleSplit and Region.Theory from C05.Realize.Production.

#### Teran Upchurch (TeranUpchurch)

* <https://github.com/1337isnot1337/bsd-further/pull/1065> Reused the solver’s merge operation to sort each row and construct its proof. The same merge now combines matching variables and removes cancelling coefficients during both sorting and elimination.

### 33 pull requests merged through 98c0a18d

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1704> Transferred integrability and the moment bound by almost-everywhere domination, preserving the pointwise lemma. Reused the centered rounding bounds for the grid.
* <https://github.com/1337isnot1337/bsd-further/pull/1705> Passed the integral bound to the limit on an increasing cover of sublevel sets. One second-moment estimate bounds both the clipping error and the mass outside the compact set.
* <https://github.com/1337isnot1337/bsd-further/pull/1707> Cleared one slot by subtracting a sign change and recovered the chosen projection by halving. Telescoping the dimensions of the projections removes the smallness hypothesis on the indexing family from four results.
* <https://github.com/1337isnot1337/bsd-further/pull/1708> Bounded the number of orbit points in a compact set by translating a finite set of group elements. This lets the partition use one normalization. Common eigenvectors of the real and imaginary parts give the joint eigenvectors of the original operators. OpenAI Codex and Cinna Davis removed the unused measurability assumption from the new orbit bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1710> Indexed the tame eigenspaces by the last block of grades. Equality of eigenvalues forces congruence modulo the order of the primitive root, hence equality inside that block. The direct sum now gives the dimension bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1711> Used only triangles with one vertex at the origin to construct the sphere measure. Scaling the half-perimeter gives the dilation identity, and the support integrals now have exactly the form needed for uniqueness.
* <https://github.com/1337isnot1337/bsd-further/pull/1712> Compared the orders of the expansions directly. Subtracting the right multiple cancels the leading coefficient, and the local argument factors out the common power before testing for a zero.
* <https://github.com/1337isnot1337/bsd-further/pull/1713> Used a product of exponents for powers and changes of scale. Uniqueness of Euclidean division now recovers the common quotient and equal first digits in the decoding proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1714> Proved that the denominator ring satisfies the localization property and lifted the ring map by sending denominators to units. Moved `imageSpan` and its three lemmas from `Silk.Factor` to `Silk.Bridge`. OpenAI Codex and Cinna Davis switched `extend_den` to local `let` and `have` bindings.
* <https://github.com/1337isnot1337/bsd-further/pull/1716> Chose strict upper bounds for the two chord lengths. The balancing weight is then positive even when a chord has length zero, so one application of the joint convexity bound covers all cases.
* <https://github.com/1337isnot1337/bsd-further/pull/1717> Used equality in distribution to compute the Gaussian absolute moment. The finite supremum is integrable by induction, and the two opposite support values for a singleton cancel.
* <https://github.com/1337isnot1337/bsd-further/pull/1719> Computed the translated coefficients once at the tangent point. A depth that occurs arbitrarily late gives a single representative that a sufficiently large power kills, covering both alternatives in the nodal separation argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1721> Cancelled the full domain dimension to identify the vertical part of a subspace. The graph proofs now use one observation that an answer with zero first coordinate has zero second coordinate. OpenAI Codex and Cinna Davis removed the redundant add, slide and square simp arguments from the three Echo proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/1722> Absorbed factors outside the layout support into the scalar. The remaining finite set lies in the support, and the same factors work on every finite superset.
* <https://github.com/1337isnot1337/bsd-further/pull/1723> Kept the product test at its original depths while shifting the second factor’s test. Subtracting the pair with second coordinate zero gives the ternary shear from three inputs.
* <https://github.com/1337isnot1337/bsd-further/pull/1724> Applied the splice and crossing inequalities to identity maps. Adding level and slack cancels the left score, leaving the upper cut to control the exchange bound. OpenAI Codex and Cinna Davis restored the intermediate equality for the total level and omitted the unused Regime assumption from both sector identity lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/1725> Minimized the reachable scale subject to a linear deficit bound. Near the infimum a soft update would lower the scale too far, and the alternative bounds the cost of clipping.
* <https://github.com/1337isnot1337/bsd-further/pull/1726> Recovered the weighted sum of indices and the weighted sum of their squares by division with remainder. The resulting variance separates distinct indices from a repeated one.
* <https://github.com/1337isnot1337/bsd-further/pull/1727> Compared a nearly minimal stable tail with its discounted gate images. The identity gate keeps the columns spanning even when the original family is empty.
* <https://github.com/1337isnot1337/bsd-further/pull/1729> Used continuity of the frequency at the identity and multiplicativity to compare nearby points. A direct bound on the mass of one step also removes the sign assumption on the area threshold.
* <https://github.com/1337isnot1337/bsd-further/pull/1730> Propagated a convergent upper bound through tensor doubling. Its divisor tends to four, and a tangent bound for the exponential controls the loss on each path step.
* <https://github.com/1337isnot1337/bsd-further/pull/1731> Shared one embedding of residue and unit classes into the negative defects. Its injectivity gives the registry bound, and recovering the residue from a lift gives rigidity.
* <https://github.com/1337isnot1337/bsd-further/pull/1732> Registered the signs of the input, its displacement from one and its logarithmic gap in one table. For positive inputs the gap is positive or both differences vanish. `registerTangent` now computes the gap directly in place of `Theory.tg`. OpenAI Codex and Cinna Davis proved `100 * U^2 ≤ U^3` in `lamp_small` to keep the proof within its existing search budget.
* <https://github.com/1337isnot1337/bsd-further/pull/1733> Read the slope from the interpolating polynomial at two shifts. Subtraction isolates the vertical derivative. The pack argument chooses a smallest witness directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1736> Identified the normalized prices at both ends of each scaling ray with Gaussian mean width. Monotonicity fixes the value at scale one. The conversion to an exact price still needs homogeneity on tensors. OpenAI Codex and Cinna Davis kept the named arguments in the three compatibility wrappers and discarded them explicitly.
* <https://github.com/1337isnot1337/bsd-further/pull/1737> Applied Taylor series additivity to the difference and the subtracted function. Cancelling the added series avoids a separate calculation with iterated derivatives.

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1706> Shared the bundle and map variables across the coherence proofs. Reused the identity, saturation and kernel formulas in the line and tensor arguments, and applied the real limit laws directly to the torsion estimates.
* <https://github.com/1337isnot1337/bsd-further/pull/1709> Shared the hypotheses in the local lattice and reduction arguments. Coprimality now uses the power bounds directly, and an order isomorphism transports intersections.
* <https://github.com/1337isnot1337/bsd-further/pull/1715> Reused the dimension and projection laws for rolled subobjects and their products. The numerator and denominator arguments for products now share their first steps, and the proof of injectivity uses the left inverse directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1720> Shared the hypotheses for product and family bounds and moved the quotient identity next to the other object lemmas. The matrix proofs now use adjoints, coordinate projections and quadratic forms directly. OpenAI Codex and Cinna Davis updated three deprecated conditional rewrites in the coordinate proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/1728> Combined equality and order parsing while preserving the zero cases. The search charges for each product before constructing it, and the measure proofs share their support and finite sum arguments. OpenAI Codex and Cinna Davis added the upstream modification notice to `Cash.Search` and retained the two monotonicity steps in `heval_congr` to use both legality witnesses.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1718> Removed two direct imports. The isomorphism transport file gets `Wall.Descend` through `Wall.StdOps` and `Wall.Plus`, and `Var.Sigma` gets `Stage.Rank` through `Stage.Cost`.
* <https://github.com/1337isnot1337/bsd-further/pull/1735> Removed the direct Schur imports from `Sweep.Bill` and `Sweep.Dup`. Both still reach Schur through `DetBlock` and `Update`.

### 25 pull requests merged through 57e257b6

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1738> Took a midpoint at twice each coefficient to realize the desired pairing. Writing a grid point as a difference of two axis points gives the speed law by translation.
* <https://github.com/1337isnot1337/bsd-further/pull/1739> Sampled each coordinate from 1 through `N`. Stretching along the sample and fixing its orthogonal complement gives the determinant and norm bounds without choosing a distinguished coordinate.
* <https://github.com/1337isnot1337/bsd-further/pull/1740> Distributed a restriction kernel over the sum in the last factor. Induction replaces one copy at a time and accounts for the index cost of each copy, including the catalyst.
* <https://github.com/1337isnot1337/bsd-further/pull/1741> Tested stable cuts only in cells whose kernels do not contain the cut. A differing coordinate puts a supported piece in every other cell kernel.
* <https://github.com/1337isnot1337/bsd-further/pull/1743> Transported the local Galois action through the isomorphism with the relative algebraic closure in the completion. Local constancy gives finite inertia orbits. OpenAI Codex and Cinna Davis used a local field instance in the proof of algebraic closedness.
* <https://github.com/1337isnot1337/bsd-further/pull/1744> Subtracted a multiple of the nonnegative integrand costing at most half the absolute integral. The excess bound gives a single witness for both estimates, and moderate mass keeps it nonzero in the residue field.
* <https://github.com/1337isnot1337/bsd-further/pull/1745> Used pairwise coprimality to combine the branch congruences. Reducing a stitched value now reuses the separation result. Modularity computes the lattice index. OpenAI Codex and Cinna Davis made the inferred index in `fork_B` anonymous.
* <https://github.com/1337isnot1337/bsd-further/pull/1746> Computed the payment for a single step from its location and drop in value. The transfer and reward estimates share the same formulas for intersecting and projecting a gap.
* <https://github.com/1337isnot1337/bsd-further/pull/1747> Bounded the sum of local losses by telescoping the drops of an antitone function. Both the quadrature and increment bounds use this estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1748> Defined `bars` by differences of endpoint values and proved linearity on cusp forms. Normalization at infinity recovers the values from periods, so the periods separate cusp forms.
* <https://github.com/1337isnot1337/bsd-further/pull/1749> Used the matrix unit product law to select an entire row in the operator sum. The commutation hypothesis still moves each coefficient past the unit.
* <https://github.com/1337isnot1337/bsd-further/pull/1750> Cancelled the left restriction from both length and scaled measure. This gives the formula on the right and lets the proof treat each split on the same family of tests.
* <https://github.com/1337isnot1337/bsd-further/pull/1751> Rounded repeated increments up to integers. The error stays bounded as the number of repetitions grows, giving one slope inequality. Applying it to the negative argument gives equality.
* <https://github.com/1337isnot1337/bsd-further/pull/1752> Read the first coordinate after permuting a uniform sheet. This gives the digit law directly and removes the separate argument comparing fibres. For a surjective homomorphism, a preimage of the difference still translates one fibre to another.
* <https://github.com/1337isnot1337/bsd-further/pull/1753> Tested the columns of the canonical frame on the chart of each grid. Cancelling the frame and projecting back to the tuple proves that the map is a bundle morphism.
* <https://github.com/1337isnot1337/bsd-further/pull/1754> Averaged the squared distance bounds along three chords with a common sample index. Minimality of the barycenters leaves a quadratic error. Taking the step size to zero puts the triple in the closed relation.
* <https://github.com/1337isnot1337/bsd-further/pull/1755> Used the idempotence of multiplication by `s` to place one representative in every higher degree. This gives a single formula for the lower terms of the residual.
* <https://github.com/1337isnot1337/bsd-further/pull/1756> Bounded the growth of a rational by its absolute numerator using positivity of the denominator. The grid and normal form proofs reuse closure and cancellation under natural scalar multiplication.
* <https://github.com/1337isnot1337/bsd-further/pull/1757> Proved eventual solvability by node induction before patching sections. The construction keeps compatible restrictions and checks the point action on projected sections. OpenAI Codex and Cinna Davis updated the deprecated conditional lemma in the compatibility step.
* <https://github.com/1337isnot1337/bsd-further/pull/1758> Lifted two points over a local ring once to obtain both the addition relation and the vanishing collinearity determinant. Associativity uses a third lift.
* <https://github.com/1337isnot1337/bsd-further/pull/1760> Took the common intersection once and bounded each loss by the valuation inequality for finite meets. The contact argument now compares the two prefixes directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1761> Integrated the ramp as the difference of two monomials. The logarithm proof reuses continuity of the entropy integrand, and the complex powers combine only where the base is nonzero.
* <https://github.com/1337isnot1337/bsd-further/pull/1762> Proved the spectator law by uniqueness of metric projection on three registers. Regrouping the two active registers gives the shear bounds, and swapping the factors gives the bounds on the first register.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1742> Removed the direct Angle imports from ReceiveProof and TransferProof. Both files import DeltaAPI, which publicly imports Angle.
* <https://github.com/1337isnot1337/bsd-further/pull/1759> Removed the private imports of AR.Cut from Adjust and Cat.Arr from Clearance. Both dependencies remain available through existing imports.

### 10 pull requests merged through 1d0f6083

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1764> Replaced the search for a larger prime in the private `frequency` lemma in `Kappa.lean` with `p * (m + 1) + 1`, which exceeds `m` and is not divisible by `p`. The Künneth argument lifts through tensor surjectivity and naturality. The other six files share local assumptions and shorten proofs about slopes, bundles, group maps, projections, complexes and metrics. OpenAI Codex and Cinna Davis updated the deprecated set membership lemma in `Slope.Ops`.
* <https://github.com/1337isnot1337/bsd-further/pull/1765> Transferred the lattice operations on valid predicates from their underlying forms. Used the pairing and projection laws to prove identities for binary biproducts and finite stacks. OpenAI Codex and Cinna Davis marked the upstream changes in `Cat.Plus`.
* <https://github.com/1337isnot1337/bsd-further/pull/1767> Grouped the chart regularity and stable stack lemmas under their common assumptions. The quotient regularity rule now follows by rewriting the bundle and regularity conditions. The flag order proofs compare values at a common base.
* <https://github.com/1337isnot1337/bsd-further/pull/1768> Defined addition, maximum and minimum of divisors with a shared pointwise construction. Each operation supplies its realization at finite places. The integral bounds use an internal representative agreeing on the support. The matrix norm estimate expands the finite diagonal projection directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1769> Defined extension on regular functions by composing and restricting ring maps. Grouped the affine base change lemmas, simplified a fiberwise equality in the descent proof and reused the grid reindexing laws. A private lemma evaluates a map from a free bundle after base change. OpenAI Codex and Cinna Davis removed an unused rewrite in the grid lifting proof.

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1770> Unified the padding argument for images and preimages. Two padded outputs agree by uniqueness because they represent the same transformed subspace. The stage proof now calls the stability and refinement lemmas directly, removing the window service class and its module.
* <https://github.com/1337isnot1337/bsd-further/pull/1771> Found an entry forced by earlier entries and used it to propagate equality of shifted windows. A finite coefficient alphabet gives a repeated window and hence a bounded period after an initial segment, up to `2t` places from the end. A factorial supplies a common multiple of the periods without assuming that the index type is finite. OpenAI Codex and Cinna Davis used a local finite instance without inlining it in the proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1772> Pulled cuts back along a presentation to detect order and pushed lifted cuts forward to prove surjectivity on cuts. Matching the host and both endpoints of a window gives essential surjectivity. This replaces three uses of spanning induction.
* <https://github.com/1337isnot1337/bsd-further/pull/1773> Used the Frobenius equation to define the quadratic order action on grids whose levels divide `J.fullN`. Completing the square and using `tr² + 1 ≤ 4q` bounds both coefficients and rules out a nonzero element of norm zero.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1774> Removed the direct imports of `HMat.DetBlock` from `Sweep.Dup` and `HMat.Schur` from `Sweep.Proof`. Both remain reachable through the other imports.

### 25 pull requests merged through 162ed0be

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1775> Chose a cochain representative once for the refinement, pullback, base change and bundle map identities. Factoring words through either summand now uses a single covering argument. Acyclicity handles all positive degrees in the base change proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1776> Used one lifting construction for arrows and cuts. It selects a preimage with the prescribed endpoints or cut bound when one exists and otherwise returns a zero arrow or the bottom cut. Distributing composition over the pairing of the two mapped projections gives the addator identities. The tensor product identity specializes naturality and the swap identity specializes `split_swap`.
* <https://github.com/1337isnot1337/bsd-further/pull/1782> Chose common finite supports in the width proofs and factored diagonal projection through coordinate selection and padding. A single restriction argument now handles both sums in the padding formula.
* <https://github.com/1337isnot1337/bsd-further/pull/1784> Shortened the dimension argument for leak bounds and used coordinate membership for the order and bottom laws on products. The subobject proofs now share the extensionality lemma. The two zone dimension proofs keep the later results on joint kernels and images intact.
* <https://github.com/1337isnot1337/bsd-further/pull/1796> Factored rule handling and caching into shared helpers in the `wt` tactic. In the Weierstrass proof, `linear_ode` now derives analyticity of `g` from analyticity of `f` and the local identity `f′ = g`. OpenAI Codex and Cinna Davis fixed the transitivity step for annotated relations and simplified the final contradiction in `surj_X`.

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1777> Integrated across the band before subdividing in height. For an infinite label type, regularity and directness make the exponential bound equivalent to exact cone rank. Additivity and strictness of rank then recover horizontal splitting. OpenAI Codex and Cinna Davis marked the existing `split` argument of `rank_of_exp` as unused.
* <https://github.com/1337isnot1337/bsd-further/pull/1778> For a weight that vanishes on the bottom zone, used the graph of a map on a restricted preimage to characterize grading with product subadditivity and to characterize rank-nullity. The two coordinate inclusions recover the product bound. Passing to subquotients subtracts the same denominator dimensions on both sides.
* <https://github.com/1337isnot1337/bsd-further/pull/1779> Applied the Newton expansion to orbits and their sums. On the kernel of the cyclic norm for a prime `p`, multiplication by `p^e` kills exactly the elements annihilated by `e * (p - 1)` successive differences. The torsion test for a function of prime period applies to its first difference, leaving the constant term free.
* <https://github.com/1337isnot1337/bsd-further/pull/1781> For a complete convex cone containing its dual, projected a displacement onto the cone and used the residual to find common bounds. The potential’s Lipschitz constant transfers to the concentric ball of one-third the radius. Testing a linear functional proves the converse. The matrix and observable proofs use the positive semidefinite case.
* <https://github.com/1337isnot1337/bsd-further/pull/1783> Characterized integral quadratic maps among functions vanishing at zero that satisfy the parallelogram law. It suffices to check the cube defect on representatives modulo doubles. When the source is divisible by two, the diagonal determines a unique symmetric biadditive pairing. OpenAI Codex and Cinna Davis made the normalization hypothesis explicit in the introduction.
* <https://github.com/1337isnot1337/bsd-further/pull/1785> Characterized `XPush` by one normalized interpolation at any interior weight. At the midpoint both scale factors are two. The affine formulas also handle translations, and the general tour construction now gives the constant tour.
* <https://github.com/1337isnot1337/bsd-further/pull/1787> Selected a measurable domain with exactly one translating element per point. One nonempty finite cost sublevel per orbit suffices when equal costs separate admissible translates. A separate transport argument handles restrictions to invariant events.
* <https://github.com/1337isnot1337/bsd-further/pull/1788> Compared iterates of two maps preserving a transitive relation. One comparison at the starting point and a one-sided interchange inequality along the first orbit suffice. The initial bounds also cover zero steps.
* <https://github.com/1337isnot1337/bsd-further/pull/1791> Characterized depth through k Witt digits by congruence modulo p^k to a finite sum of bounded Teichmüller elements. The sum gives a lift at the same depth at every precision. This yields a torsion criterion for cells and a row representing the original linear map. OpenAI Codex and Cinna Davis marked `ha` and `hl` in `cell_lift_p` and `ha` in `lift_row` as unused without changing either signature.
* <https://github.com/1337isnot1337/bsd-further/pull/1798> Characterized unique descent of smooth adelic sections by local compatibility. Locally constant, covariant away values extend uniquely to a spherical section without an explicit density hypothesis. OpenAI Codex and Cinna Davis kept the named argument `dense` in `extend_sph` for existing callers.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1780> Removed two direct imports. `Envelope.Present` still reaches `Cat.Image` through `Cat.Cancel`, and `Conservation.Tensor` reaches `Conservation.Rule` through `Chain` and `Rules`.
* <https://github.com/1337isnot1337/bsd-further/pull/1786> Removed two direct imports. `Flags.Canonical` still imports `ScoreProof` through `Flags.Basic`. The public path from `Extension.Vertical` to `Slide.RightProof` runs through `BareProof.Polar` and `Slide.Boost`.
* <https://github.com/1337isnot1337/bsd-further/pull/1789> Removed two direct imports. Gaussian still gets the width definitions through IceLimits, and MarkerProof gets the width rank through LitMult.API and LitMult.Proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1790> Removed two direct imports. Unary.RR still imports Unary.Cube through Unary.Points, and Cat.Back.API imports Cat.Sub through Cat.Length.Basic.

#### Almantas Zemblys (rEphEOn)

* <https://github.com/1337isnot1337/bsd-further/pull/1792> Bounded the volume loss from all edges incident to one vertex with a single probe. Removing one vertex’s incident edges at a time recovers the volume bound. The zero-center argument uses the same estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1793> Transferred the Gaussian gap by repeatedly averaging independent pairs. Each step halves the variance and bounds the expected squared midpoint magnitude by four times the previous expectation. For a fixed positive lower bound on the mean magnitude on sign vectors, the Gaussian gap has a positive lower bound independent of the data.
* <https://github.com/1337isnot1337/bsd-further/pull/1794> Averaged directly over folded grades. Translation preserves the folded width and the summand rank, and the pencil estimate charges only the missing immediate predecessor. This removes the two cell construction modules.
* <https://github.com/1337isnot1337/bsd-further/pull/1795> Used a bilinear form to evaluate the two features directly in angular deconvolution. Pullback acts on both arguments. The sharper evaluation bound offsets the larger form bound, preserving the inversion estimate.
* <https://github.com/1337isnot1337/bsd-further/pull/1799> At each point, transported the first column evaluation to the target of the second and took their difference on the direct sum. Rank–nullity at one sufficiently large sample point bounds the common kernel by the rank of the first column.
* <https://github.com/1337isnot1337/bsd-further/pull/1800> Compared the two capacities one cell apart. Their supporting slopes bound each gap times the cell width by the increment of a single difference, so the sum telescopes and continuity gives the limit.

### 29 pull requests merged through 5355648a

#### Mack Ianni (mack-dot)

* <https://github.com/1337isnot1337/bsd-further/pull/1801> Recovered a unique linear isometry from mixed inner products against a spanning subfamily and a one-sided norm bound. Four quaternionic paths determine the gauge. For Gaussian families, mixed covariances and a variance bound recover equality in law when the selected observables span the source family in L².
* <https://github.com/1337isnot1337/bsd-further/pull/1803> The product over the distinct SL₂(ℤ) translates is the minimal polynomial over K(j) exactly when every coefficient automorphism fixing K sends the given function to one of those translates. OpenAI Codex and Cinna Davis retained the nonzero level argument in five corollaries for callers that supply it explicitly.
* <https://github.com/1337isnot1337/bsd-further/pull/1806> Proved that amplified soft bounds transfer exactly when the infimum of the logarithmic cost per copy is zero. The wire trial now groups all words with equal score, even when their histograms differ. For a pair of marginals, both costs must be small at the same degree.
* <https://github.com/1337isnot1337/bsd-further/pull/1807> Characterized the test sets that force both affine slope bounds. The test points and their images under `t ↦ −t / (1 + tk)` must both be unbounded above. Doubling gives the required sizes for the strain argument. For mixed determinants the supporting secant gives monotonicity, and admissible backward steps give the upper bound.
* <https://github.com/1337isnot1337/bsd-further/pull/1808> Bounded the variance of a split by its energy gain, with equality when the first moments agree. For a Bernoulli rate c, fixed rows now need only c(1 − c) ≤ 4κ²n. Scaling the numerator and denominator preserves the rate when more independent rows are needed.
* <https://github.com/1337isnot1337/bsd-further/pull/1811> Showed that a divergent reciprocal sum gives three primes with the same integral trace and nearby phases in one log window. For a closed subgroup, divergence is equivalent to containing every pure time translation and a phase of trace zero at time zero. This makes every prime admissible. Phase generation is needed to conclude that the subgroup is the whole group.
* <https://github.com/1337isnot1337/bsd-further/pull/1812> Proved that one positive window width suffices to test the normalized limit of a weighted prime sum, even for signed unbounded weights. For nonnegative multiples of log p / p, the window test is equivalent to unit logarithmic density. The finite quotient argument now uses the cumulative limit directly.
* <https://github.com/1337isnot1337/bsd-further/pull/1813> Equated mixed derivative and forward difference equations for polynomials when each forward step stays in the domain and preserves the prescribed value. Applied the four-point identity to homogeneous quadratics and recovered a mixed entry on a translated fibre without polarization. OpenAI Codex and Cinna Davis retained the named shell and tint hypotheses in `mixed_diff` for existing callers.
* <https://github.com/1337isnot1337/bsd-further/pull/1814> Equated validity with precision at height zero on every translated window. Depth is equivalent to precision at the scaled height for all sufficiently negative starts. These criteria give the finite subring laws and show that cell projections preserve validity. The ghost lemmas now come from `W.Depth`. OpenAI Codex and Cinna Davis preserved the argument order of `precise_ghosts` for explicit calls after its move to `W.Depth`.
* <https://github.com/1337isnot1337/bsd-further/pull/1815> Characterized when an additive prescription extends to a homomorphism and where all real extensions agree. Applied the criterion to canonical gauges and tower characters. Equal site histograms now give an exact test for extending scores from a sparse tensor support, and every such extension yields the same reader bills.
* <https://github.com/1337isnot1337/bsd-further/pull/1816> Characterized regular measures on clopen tests by nonnegative monotone masses and exact splitting of directed gaps. The joins agree with unions on a common set of full measure. The same criterion gives the patch and cylinder laws and the positive-scale colength test.
* <https://github.com/1337isnot1337/bsd-further/pull/1817> Equated stable range one with a constrained factorization of determinant-one matrices. Three fixed unipotents generate each principal congruence quotient. Every element has an ordered expression using four powers, with the lower generator used twice.
* <https://github.com/1337isnot1337/bsd-further/pull/1818> Showed that a live trace and a second trace satisfying the trace laws agree on all closed walks if they agree through length five. A single move for the phase product lowers the bound to four, including for a skeleton with a live compass. OpenAI Codex and Cinna Davis removed one unused simplification argument from the four-step proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1819> Proved that one-step exactness gives every block of a descending filtration. Applied the result to Witt rectangles and branch jets. At an arbitrary cutoff, one lift at the attained depth of a nonzero evaluation works for all jet precisions.
* <https://github.com/1337isnot1337/bsd-further/pull/1820> Proved that individual catalysts for a finite family of comparisons can be combined once and reused for all multiplicities. Applied the result to route costs, polynomial increments and powers. Characterized when a single join gives the worst comparison over all contexts. OpenAI Codex and Cinna Davis corrected the explanation of why diminishing returns imply monotonicity. They retained the axiom-free induction for plain powers.
* <https://github.com/1337isnot1337/bsd-further/pull/1821> Showed that a surviving product of n elements of a left ideal gives at least p^(n + 1) elements in the cyclic module when no ideal element fixes a nonzero vector there. Derived a logarithmic bound per depth and applied it to muted scripts.
* <https://github.com/1337isnot1337/bsd-further/pull/1822> Characterized valuations on seed cuts using rank-nullity for the two biproduct projections. The tests also characterize the unique extension to a real-valued charge on a simulation. Strict monotonicity and a zero label give a ranked simulation preserving intersections.
* <https://github.com/1337isnot1337/bsd-further/pull/1823> Characterized primality by containment after replacing a single factor in a finite product of additive spans. Only the full ambient product has to lie in the ring. Applied the criterion to extract a pure power and choose one base that avoids a finite family of primes.
* <https://github.com/1337isnot1337/bsd-further/pull/1824> Characterized cancellation modulo a by preimages of two-generator ideals. Used the same induction to detect precision from successive digits in Witt vectors and integers. Described depth by an intersection of scalar ideals and showed how multiplication by a power of p shifts it.
* <https://github.com/1337isnot1337/bsd-further/pull/1825> Identified the sum of midpoint thresholds with the difference of two tangents to the square function. This gives a sharp score gap in terms of the distance between grid indices. The tile selection argument now needs trimming only in the y coordinate. OpenAI Codex and Cinna Davis adjusted spacing in the new formulas.
* <https://github.com/1337isnot1337/bsd-further/pull/1826> Characterized signed cones by scalar inequalities. Proved that nonnegative moderate scalars are exactly the multipliers that preserve approximate order. Showed that monotone linear sums preserve relative smallness without a bound on the total mass.
* <https://github.com/1337isnot1337/bsd-further/pull/1827> Proved that the pairing detects every mixed rank when the marginal ranks scale and the mixed ranks satisfy a one-sided bound. For capped flags, mass transport at any nonzero exponent detects preservation of intersections with the chosen cut. OpenAI Codex and Cinna Davis updated a deprecated lemma name in the proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1828> Derived a dimension identity by projecting a restricted relation onto each factor. It characterizes graphs of unique HX morphisms and bounds the combined change in the image and preimage by the two input leaks.
* <https://github.com/1337isnot1337/bsd-further/pull/1829> Characterized two slope bounds by the cuts strictly between them. The two endpoint estimates reduce the coarse fence margin from twice the bin width to three halves of it. Equal weights on adjacent bins show that this is sharp for that orientation test.

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1804> Used one integral estimate for both signs of the gap and a common bound for the two atoms. The matrix argument keeps the pivot row unscaled. OpenAI Codex and Cinna Davis replaced five deprecated rewrites in `profile_gap` with `ite_eq_left` and `ite_eq_right`.
* <https://github.com/1337isnot1337/bsd-further/pull/1809> Proved that integration commutes with finite averages and reused the identity in the dimension estimates. OpenAI Codex and Cinna Davis retained the normalized strain bound in `fill` and removed two unused simplification rules from `test_eq`.
* <https://github.com/1337isnot1337/bsd-further/pull/1810> Used the pushforward bound for sums over a tensor coordinate. The general price still requires an injective map for weighted contraction, while a flexible price allows repetitions. A common bound on finite sums now controls both short entries and the number of tests after substitution. OpenAI Codex and Cinna Davis switched the two support tests to Lean’s current name for the conditional identity. They also removed two unused simplification rules in the duality proof.
* <https://github.com/1337isnot1337/bsd-further/pull/1830> Used one integration formula for both shifted ladders in the proof of `account`. The reserve estimate now chooses a common upper bound for the jump depths. The final lift price bound keeps its original hypotheses and conclusion.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1805> Removed two direct imports. `Slide.Prepare` still gets `Slide.Boost` through `Slide.Normalize` and `BareProof.Polar`. `Outer.Quadratic` gets `CFT.Done` through `Match.Done` and `Match.Cubic`.

### 7 pull requests merged through fc847aa1

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1833> Used a single entry calculation for both the matrix sum and the column bound. Factored out the estimate for additive maps and used the word bijection to prove that every parity value occurs. OpenAI Codex and Cinna Davis used the marginal cover in `val_mv` and kept the original assumption in `rotation` by using it to choose a separating coordinate.
* <https://github.com/1337isnot1337/bsd-further/pull/1836> Applied the limit chain theorem directly in the grid construction. The shifted stages now use monotonicity and the bound `t ≤ n + t` to pass the threshold.
* <https://github.com/1337isnot1337/bsd-further/pull/1837> Used `Fin.snocEquiv` to write the average over extended histories as a product average. Bounded the absolute value of the credit using its range. OpenAI Codex and Cinna Davis added the modification notice to `Slit`.
* <https://github.com/1337isnot1337/bsd-further/pull/1838> Proved positivity of the mixed dot product from `no_nonpos` and positivity on the diagonal. Reused `prepend_all` for the concatenation and finiteness conditions in the routing argument.
* <https://github.com/1337isnot1337/bsd-further/pull/1839> Applied `maximal_list_test` directly to both bids and offers. In `Full.mem`, wrote each product after insertion as a power of the new bid times an old bid.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1834> Removed the direct imports of `Coh.Tensor` from `Diagonal` and `Shipping`. Both modules still import it through `Clip` and `Boxing`, respectively.
* <https://github.com/1337isnot1337/bsd-further/pull/1835> Removed the redundant imports of `Coh.Tensor` in `Price` and `Mixed`. The public imports of `Cost.Theory` and `PackProof.Service` still bring in the tensor lemmas.

### 10 pull requests merged through b5ad6e47

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1840> Shared the hypotheses for the grade and product lemmas. In the boundary argument, reused the representation of each flag to prove the flow estimate and pass to the limit.
* <https://github.com/1337isnot1337/bsd-further/pull/1843> Grouped the axis-pair identities with the layout definitions. In the triangle argument, used the map of each bar to bound the image of their intersection.
* <https://github.com/1337isnot1337/bsd-further/pull/1845> Moved the meet and join limit lemmas next to the definition of `Approaches`. The fee estimate in `Small.fee_cap` now sits beside the other bounds and still needs only the order inequality.
* <https://github.com/1337isnot1337/bsd-further/pull/1846> In `avg_plug_sign`, rewrote the Gaussian average as a constant average over signs. In `of_weight`, used the division inequality that gives the factors in the required order.

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1841> Removed the direct imports of `Coh.Mul` from `Euler.Local` and `Stage.Rank`. The remaining paths start with `Loc.Killed` and `Loom.Assemble`, respectively.
* <https://github.com/1337isnot1337/bsd-further/pull/1842> Removed the direct imports of `Coh.Tensor` from `Movement` and `Subset`. Both files still import its lemmas through `Loom.Assemble` and `Batch.Rounds`, respectively.
* <https://github.com/1337isnot1337/bsd-further/pull/1847> Removed the direct imports of `HMat.Basic` from `Assembly.Blend` and `Assembly.Profile`. Both files still expose its lemmas through `Assembly.LaneBox`.
* <https://github.com/1337isnot1337/bsd-further/pull/1848> Removed the direct imports of `Coh.Tensor` from `Slide.Normalize` and `Renew.StableProof`. The public import paths begin with `BareProof.Polar` and `D.LocalProof`, respectively.
* <https://github.com/1337isnot1337/bsd-further/pull/1849> Removed the direct imports of `HMat.Basic` from `Assembly.Calibration` and `Assembly.Call`. The public paths through `Assembly.Display` and `Assembly.Eval` preserve the same dependencies.
* <https://github.com/1337isnot1337/bsd-further/pull/1850> Removed the public import of `HMat.Basic` from `Matrix.Lipschitz` and the ordinary import from `First.Lift`. The public routes through `Matrix.Repeat` and `Qry.Law` keep the declarations available.

### 5 pull requests merged through 1b85127e

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1851> Removed the direct imports of `HMat.Basic` from `Assembly.Score` and `Assembly.Variance`. Both files still expose the matrix lemmas through `Assembly.Mixture`.
* <https://github.com/1337isnot1337/bsd-further/pull/1852> Removed the direct imports of `HMat.Basic` from `Assembly.LaneBox` and `Rec.Witness`. Both modules retain the public import path through `Qry.Law`.
* <https://github.com/1337isnot1337/bsd-further/pull/1853> Removed the direct imports of `HMat.Basic` from `Dimension` and `Frames.Album`. Both modules still use its lemmas through their private imports of `HMat.Diag`.
* <https://github.com/1337isnot1337/bsd-further/pull/1855> Removed the direct imports of `HMat.Basic` from `Site.Row` and `Var.Projection`. The public import paths through `Site.Tie` and `Qry.Law` still expose the matrix lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/1856> Removed the direct imports of `HMat.Basic` from `First.Turn` and `Var.Path`. The public paths through `First.Lower` and `Var.Clamp` preserve access to the same lemmas.

### 6 pull requests merged through 179b33f2

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1857> Removed the direct imports of `HMat.Basic` from `Match.TraceBounds` and `Match.TraceStep`. Both modules still reach the matrix lemmas through the public imports of `Match.Request`.
* <https://github.com/1337isnot1337/bsd-further/pull/1859> Removed the direct imports of `HMat.Basic` from `Assembly.Display` and `Assembly.Mixture`. Their public paths start at `PreRaw.Gateway` and `Assembly.Call`, respectively.
* <https://github.com/1337isnot1337/bsd-further/pull/1860> Removed two direct imports of `HMat.Basic`. `PreRaw.Ready` still reaches the matrix lemmas through `PreRaw.Letter`, and `PreRaw.Unary` through `PreRaw.Law`.
* <https://github.com/1337isnot1337/bsd-further/pull/1861> Removed redundant imports of `HMat.Basic` from `Assembly.Response` and `World.RawGroup`. The two public import paths go through `Assembly.Calibration` and `World.Guard`.
* <https://github.com/1337isnot1337/bsd-further/pull/1862> Removed redundant imports of `HMat.Basic` from `Stage.Plane` and `Cal.TicketAPI`. The first path goes through `World.RawGroup` and `World.Guard`, and the second goes through `Cal.Ticket`.
* <https://github.com/1337isnot1337/bsd-further/pull/1863> Removed direct imports of `HMat.Diag` from `Sweep.Step` and `Var.Jump`. Both files still reach it through public imports, starting with `Sweep.Dup` and `Var.Clamp`.

### 8 pull requests merged through 947ae859

#### trentmeta

* <https://github.com/1337isnot1337/bsd-further/pull/1864> Removed the direct imports of `HMat.Basic` from `Variation.Cylinder` and `Variation.Problem`. The public paths through `Variation.Success` and `Variation.Plan` still expose the matrix lemmas.

#### k-irona

* <https://github.com/1337isnot1337/bsd-further/pull/1865> In `Frame.FinJoin`, split a finite pattern by filtering it against each of two sets. Reused frame parameters in the limit and slope proofs.
* <https://github.com/1337isnot1337/bsd-further/pull/1866> In `Trials.Decoder`, used measurability of the label to prove the measure-preserving property directly. Scoped the assumptions for the coordinate and rectangle lemmas in `Trials.Moments`.
* <https://github.com/1337isnot1337/bsd-further/pull/1867> Shortened the proofs of `controls_nil` and `twice_relays` in `Gaussian.Clones` and grouped the round lemmas in `Gaussian.Turns`.
* <https://github.com/1337isnot1337/bsd-further/pull/1868> Bounded the size of `p.todo` with `Finset.card_le_univ` in `Seek.AdvanceProof`. Kept the readiness hypothesis local to the proofs that use it.
* <https://github.com/1337isnot1337/bsd-further/pull/1869> In `Search.Plan`, proved `At.keep` by applying `congrArg` to the equality of the block indices. Shared the parameters of the patch lemmas.
* <https://github.com/1337isnot1337/bsd-further/pull/1870> Grouped the definition of `Determines` with its reflexivity and transitivity proofs in `Grid.Solve`. Narrowed the scope of the tower laws in `Grid.CloudCompare`.
* <https://github.com/1337isnot1337/bsd-further/pull/1872> Used `eventually_dawn` to prove the limit of `State.n` in `Dusk.Asset` and grouped `issue_bank` with `bank_neg` in `Dusk.Tap`.

## Where the savings came from

* The new argument transports the local polynomials and compares multiplicative coefficients on prime powers. It reuses the modular form that supplied the continuation. The older geometric route to the coefficient identity falls outside the import graph.
* The rank argument uses the short-model point bound at the actual order of vanishing. This avoids passing through arbitrary smaller families, independence modulo torsion and several packaged versions of the two bounds. The analytic estimates now use the same modular continuation as the lower argument.
* At the first checkpoint, inlining single-use proof applications in the lower-bound assembly reduced 754 declarations to 252 and 6,523 lines to 1,888. Shared arguments retained names. The 71.1% change applies to this assembly alone.
* The polynomial tactic uses one signed evaluation and direct identities in place of a general quadratic-extension evaluator. At that checkpoint the two central modules went from 764 to 522 lines. Five affected files together lost 243 lines.
* An earlier commit removed 1,368 imports. Each had an earlier retained import providing the same module through public edges with the required visibility.
* The Chebotarev calculation uses the cyclic character estimate from modularity. Enlarging the finite quotient by a cyclotomic coordinate makes the exceptional part of each fiber arbitrarily small. The upper and lower estimates also share the short-interval Rankin bound.
* Two differences of the same integrated prime sum give the triangular weights for the upper bound. Along a finite grid of offsets, the second differences telescope. A uniform bound on the first difference controls the two endpoints. The analytic argument now continues the equation L′ = GL for the modular L-function, using the full Euler logarithm, including the bad primes.
* Both rank bounds now start with the same arithmetic price construction. Restricting the larger space to the required dimension and using configurations without script tokens supplies the upper proof. The archimedean estimate holds pointwise, so it can be averaged directly.
* Both rank bounds use the same short Weierstrass model and the same estimates on its prime traces. Comparing local polynomials identifies the traces outside a finite set of primes. Both analytic estimates apply to the given L-function. A single Mellin continuation supplies its Euler series and the growth estimate for the completed function.
* One tensor rate space serves both uses of the width formula. This drops a second copy of the tensor definitions, theorems about changes of field, and the transport between the two copies.
* The row for d6e72c44 counts 1,129 modification notices. Each later count includes all notices present in that revision.

## Verification boundary

### 947ae859

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/947ae859b31b0154f3263fedad1c09ff9259440a>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 290 project modules and reused 12,988 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,278 project modules. It checked 382,246 declarations, including 251,025 theorems and 57,438 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,631 distinct direct dependencies matched the sources.

At the time of this update, the solution and challenge had both been exported for this revision. The independent comparison was still pending. Comparator last matched the solution at <https://github.com/1337isnot1337/bsd-further/commit/5355648a5d27f3606239d4fabcf19cae4c8e247c> to the separately compiled challenge using Lean’s built-in kernel. Nanoda was disabled. The exporter ran without Landlock sandboxing.

### 179b33f2

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/179b33f24f2bd7ec6cd0e401a3093755207672e8>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 122 project modules and reused 13,156 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,278 project modules. It checked 382,242 declarations, including 251,023 theorems and 57,437 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,633 distinct direct dependencies matched the sources.

At the time of this update, the solution and challenge had both been exported for this revision. The independent comparison was still pending. Comparator last matched the solution at <https://github.com/1337isnot1337/bsd-further/commit/5355648a5d27f3606239d4fabcf19cae4c8e247c> to the separately compiled challenge using Lean’s built-in kernel. Nanoda was disabled. The exporter ran without Landlock sandboxing.

### 1b85127e

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/1b85127efa4bda1908e63cb4e0f9eb8033c9a79a>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 49 project modules and reused 13,229 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,278 project modules. It checked 382,242 declarations, including 251,023 theorems and 57,437 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,645 distinct direct dependencies matched the sources.

At the time of this update, the solution and challenge had both been exported for this revision. The independent comparison was still pending. Comparator last matched the solution at <https://github.com/1337isnot1337/bsd-further/commit/5355648a5d27f3606239d4fabcf19cae4c8e247c> to the separately compiled challenge using Lean’s built-in kernel. Nanoda was disabled. The exporter ran without Landlock sandboxing.

### b5ad6e47

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/b5ad6e47f895be079e5ded8cabb352f2dcbf6dcd>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 389 project modules and reused 12,889 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,278 project modules. It checked 382,242 declarations, including 251,023 theorems and 57,437 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,655 distinct direct dependencies matched the sources.

At the time of this update, the solution and challenge had both been exported for this revision. The independent comparison was still pending. Comparator last matched the solution at <https://github.com/1337isnot1337/bsd-further/commit/5355648a5d27f3606239d4fabcf19cae4c8e247c> to the separately compiled challenge using Lean’s built-in kernel. Nanoda was disabled. The exporter ran without Landlock sandboxing.

### fc847aa1

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/fc847aa1d82366db69b2c3b21904e40cdc81dab4>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 177 project modules and reused 13,101 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,278 project modules. It checked 382,234 declarations, including 251,018 theorems and 57,435 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,667 distinct direct dependencies matched the sources.

At the time of this update, the solution and challenge had both been exported for this revision. The independent comparison was still pending. Comparator last matched the solution at <https://github.com/1337isnot1337/bsd-further/commit/5355648a5d27f3606239d4fabcf19cae4c8e247c> to the separately compiled challenge using Lean’s built-in kernel. Nanoda was disabled. The exporter ran without Landlock sandboxing.

### 5355648a

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/5355648a5d27f3606239d4fabcf19cae4c8e247c>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 8,473 project modules and reused 4,805 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,278 project modules. It checked 382,220 declarations, including 251,014 theorems and 57,421 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,671 distinct direct dependencies matched the sources.

At the time of this update, the solution and challenge had both been exported for this revision. The independent comparison was still pending. Comparator last matched the solution at <https://github.com/1337isnot1337/bsd-further/commit/162ed0be2e4f362a44c1e32b1751e9b6f3ab5b7f> to the separately compiled challenge using Lean’s built-in kernel. Nanoda was disabled. The exporter ran without Landlock sandboxing.

### 162ed0be

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/162ed0be2e4f362a44c1e32b1751e9b6f3ab5b7f>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 8,854 project modules and reused 4,416 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,270 project modules. It checked 381,887 declarations, including 250,717 theorems and 57,392 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,645 distinct direct dependencies matched the sources.

Comparator matched the solution to the separately compiled challenge using Lean’s built-in kernel. The configuration disables Nanoda. The exporter ran without Landlock sandboxing.

### 1d0f6083

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/1d0f6083cb16b8c5677bc4b2b9f6dfb8fb9edf89>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 960 project modules and reused 12,307 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,267 project modules. It checked 381,853 declarations, including 250,641 theorems and 57,448 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,639 distinct direct dependencies matched the sources.

Comparator checked the earlier revision <https://github.com/1337isnot1337/bsd-further/commit/57e257b6d77deaaf864be683a97957916953ebb5>. Lean’s built-in kernel accepted the proof and Comparator matched it to the separately compiled challenge. The configuration disables Nanoda. The exporter ran without Landlock sandboxing. This comparison covers only that earlier revision.

### 57e257b6

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/57e257b6d77deaaf864be683a97957916953ebb5>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 6,119 project modules and reused 7,149 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,268 project modules. It checked 381,886 declarations, including 250,670 theorems and 57,443 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,643 distinct direct dependencies matched the sources.

Comparator matched the solution to the separately compiled challenge using Lean’s built-in kernel. The configuration disables Nanoda. The exporter ran without Landlock sandboxing.

### 98c0a18d

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/98c0a18d37d1d863c6fac0cf15461831ef382462>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 3,125 project modules and reused 10,145 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,270 project modules. It checked 381,909 declarations, including 250,683 theorems and 57,410 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,648 distinct direct dependencies matched the sources.

Comparator checked the earlier revision <https://github.com/1337isnot1337/bsd-further/commit/9366ae5b217ed65d9cd5928d31e7e0c793c0818e>. Lean’s built-in kernel accepted the proof and Comparator matched it to the separately compiled challenge. The configuration disables Nanoda. The exporter ran without Landlock sandboxing. This comparison covers only that earlier revision.

### dd1313ad

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/dd1313ad404aff812dc1ea6a44a2b1a37baacc3c>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 7,371 project modules and reused 5,899 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,270 project modules. It checked 381,919 declarations, including 250,698 theorems and 57,412 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,652 distinct direct dependencies matched the sources.

Comparator checked the earlier revision <https://github.com/1337isnot1337/bsd-further/commit/9366ae5b217ed65d9cd5928d31e7e0c793c0818e>. Lean’s built-in kernel accepted the proof and Comparator matched it to the separately compiled challenge. The configuration disables Nanoda. The exporter ran without Landlock sandboxing. This comparison covers only that earlier revision.

### 61058e6c

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/61058e6cca9c4e38ade3735fd3a194caa0a966d3>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Lake compiled 8,666 project modules and reused 4,603 with matching sources and dependencies. Both the actual and abstract input checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. Lean repeated the earlier unused-variable warnings in `RankCircuits.Freeze.ClickSlope` and `RankCircuits.Pool.Tiny`.

The axiom scan covered all 13,269 project modules. It checked 381,949 declarations, including 250,719 theorems and 57,425 private entries. These counts overlap. No entries were skipped. Every declaration used only the permitted axioms, and all 35,650 distinct direct dependencies matched the sources.

Comparator checked the earlier revision <https://github.com/1337isnot1337/bsd-further/commit/9366ae5b217ed65d9cd5928d31e7e0c793c0818e>. Lean’s built-in kernel accepted the proof and Comparator matched it to the separately compiled challenge. The configuration disables Nanoda. The exporter ran without Landlock sandboxing. This comparison covers only that earlier revision.

### 58b8ae11

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/58b8ae112e38d05cfcafedcbd480ab2ddc0a3e11>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Both checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. One used the actual inputs and the other used abstract inputs.

All 13,268 project modules were reachable from the theorem. Lake compiled 7,202 modules in this build and reused 6,066. Lean reported unused variables in `RankCircuits.Pool.Tiny` and `RankCircuits.Freeze.ClickSlope`. Both files are unchanged since <https://github.com/1337isnot1337/bsd-further/commit/7093d27c95ec24748244b0a2a49317d0f1c04436>.

At this revision, Lean’s axiom records for 381,978 safe declaration entries listed no additional axioms. These entries include 250,739 theorems and 57,437 private entries. The two counts overlap. The scan skipped 0 entries marked unsafe. All 35,650 direct imports between project modules matched the source files.

At <https://github.com/1337isnot1337/bsd-further/commit/9366ae5b217ed65d9cd5928d31e7e0c793c0818e>, Comparator matched the solution to the separately compiled challenge. Lean’s built-in kernel accepted the proof. The configuration disables Nanoda. The exporter ran on a host without Landlock sandboxing. The comparison covers that earlier revision only.

### 042aec8f

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/042aec8fdb33d4c2741f9c8a870d09d487409264>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Both checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. One used the actual inputs and the other used abstract inputs.

All 13,269 project modules were reachable from the theorem. Lake compiled 4,762 modules in this build and reused 8,507. Lean reported unused variables in `RankCircuits.Pool.Tiny` and `RankCircuits.Freeze.ClickSlope`. Both files are unchanged since <https://github.com/1337isnot1337/bsd-further/commit/7093d27c95ec24748244b0a2a49317d0f1c04436>.

At this revision, Lean’s axiom records for 382,079 safe declaration entries listed no additional axioms. These entries include 250,793 theorems and 57,478 private entries. The two counts overlap. The scan skipped 0 entries marked unsafe. All 35,649 direct imports between project modules matched the source files.

At <https://github.com/1337isnot1337/bsd-further/commit/9366ae5b217ed65d9cd5928d31e7e0c793c0818e>, Comparator matched the solution to the separately compiled challenge. Lean’s built-in kernel accepted the proof. The configuration disables Nanoda. The exporter ran on a host without Landlock sandboxing. The comparison covers that earlier revision only.

### 9035eb10

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/9035eb1081b1324445cad74a3e2316f4f8badd67>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Both checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. One used the actual inputs and the other used abstract inputs.

All 13,285 project modules were reachable from the theorem. Lake compiled 3,200 modules in this build and reused 10,085. Lean reported unused variables in `RankCircuits.Pool.Tiny` and `RankCircuits.Freeze.ClickSlope`. Both files are unchanged since <https://github.com/1337isnot1337/bsd-further/commit/7093d27c95ec24748244b0a2a49317d0f1c04436>.

At <https://github.com/1337isnot1337/bsd-further/commit/9366ae5b217ed65d9cd5928d31e7e0c793c0818e>, Comparator matched the solution to the separately compiled challenge. Lean’s built-in kernel accepted the proof. The configuration disables Nanoda. The exporter ran on a host without Landlock sandboxing. The comparison covers that earlier revision only.

### a7215d7a

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/a7215d7a70e397207f95dac1a8206ca7ed47ce31>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Both checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. One used the actual inputs and the other used abstract inputs.

All 13,285 project modules were reachable from the theorem. Lake compiled 213 modules in this build and reused 13,072. Lean reported unused variables in `RankCircuits.Pool.Tiny` and `RankCircuits.Freeze.ClickSlope`. Both files are unchanged since <https://github.com/1337isnot1337/bsd-further/commit/7093d27c95ec24748244b0a2a49317d0f1c04436>.

At <https://github.com/1337isnot1337/bsd-further/commit/9366ae5b217ed65d9cd5928d31e7e0c793c0818e>, Comparator matched the solution to the separately compiled challenge. Lean’s built-in kernel accepted the proof. The configuration disables Nanoda. The exporter ran on a host without Landlock sandboxing. The comparison covers that earlier revision only.

### e0017652

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/e0017652982c188b9813a2fd03fe78b2be22aca6>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Both checks of `Join.Part24` matched the expanded types and proofs of 31 declarations. One used the actual inputs and the other used abstract inputs.

All 13,285 project modules were reachable from the theorem. Lake compiled 12 modules in this build and reused 13,273. Lean reported warnings in 4 files unchanged since <https://github.com/1337isnot1337/bsd-further/commit/7093d27c95ec24748244b0a2a49317d0f1c04436>.

### 9366ae5b

The four changes since the preceding measurement removed 37 lines. The closure check reached all 13,285 tracked modules in the weak BSD proof. Lean checked the seven edited modules and eleven callers, including `Press.Protocol`. Lean suggested replacing `letI` with `let` in two proofs. After those edits, the focused build passed without warnings. The 23 declarations checked used only `propext`, `Classical.choice` and `Quot.sound`.

After the focused build, Lean checked the full theorem at <https://github.com/1337isnot1337/bsd-further/commit/9366ae5b217ed65d9cd5928d31e7e0c793c0818e> using only `propext`, `Classical.choice` and `Quot.sound`. Both Join checks matched 31 expanded types and proofs. Comparator later matched the solution to the original challenge using Lean’s built-in kernel.

### f99e24a0

The two proof changes since the previous measurement removed 29 lines. The closure check reached all 13,285 tracked proof modules. Focused Lean builds covered the five edited modules, all four direct callers outside that set and two more downstream callers. Each build used matching project sources and imports, including the cached dependencies. The 17 declarations checked used only `propext`, `Classical.choice` and `Quot.sound`.

The last complete check of the weak BSD statement and its axioms covered the earlier proof tree at <https://github.com/1337isnot1337/bsd-further/pull/1228>. The full proof and the independent comparison remain unverified at this revision.

### c0c20290

The five proof changes since the last measurement removed 35 lines. The closure check reached all 13,285 tracked proof modules. Focused Lean builds covered the 11 changed modules and 15 direct callers, including cached modules whose source and project imports matched.

The most recent complete check of the weak BSD statement and its axioms covered the earlier proof tree at <https://github.com/1337isnot1337/bsd-further/pull/1228>. The full proof and the independent comparator still need verification at this revision.

### 6d8b2c80

The 55 proof changes since the last measurement touched 167 Lean file versions and 267 direct caller versions. Each version and its transitive project imports matched a successful build, including builds that reused compiled modules. The counts exclude deleted files and count a file again when a later pull request changes it. The closure check reached all 13,285 tracked project modules.

Both Join checks and the weak BSD statement and axiom checks passed on the tree merged in <https://github.com/1337isnot1337/bsd-further/pull/1228>. The actual-input check first exposed two obsolete arguments in the test harness. <https://github.com/1337isnot1337/bsd-further/pull/1264> removed those arguments and kept the third one where the proof still needs it.

The full proof and the independent comparator still need verification at this revision.

### 24488374

The 270 proof changes since the last measurement touched 2,611 Lean file versions and 2,882 direct caller versions. Each version and its transitive project imports matched a successful Lean build. These counts include a file again when another pull request changes it. They exclude deleted files. The import check found every tracked module reachable.

Each merge produced the expected Git tree. The checks above cover the affected modules and their direct callers. The full theorem and the independent comparator still need to be checked on this revision.

### 95266c96

The Lean sources, package settings, comparator challenge and checks at this revision match the trial that checked the statement of `WeierstrassCurve.Affine.Rat.weakBSD`. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The last incremental pass built 1,693 modules and reused 11,638. The actual-input and abstract-input Join checks both passed on that trial. There was no independent comparator run for this revision.

Each of the 114 merges produced its expected Git tree. The combined proof has five fewer reachable modules and 6,640 fewer lines than the previous measurement. The formatting, style and import checks passed on that tree.

### Earlier build at 7093d27c

Lean checked the full statement of `weakBSD` on a trial with the same Git tree as [7093d27c](https://github.com/1337isnot1337/bsd-further/commit/7093d27c95ec24748244b0a2a49317d0f1c04436). It reported only `propext`, `Classical.choice` and `Quot.sound`. Both Join comparisons matched the expanded types and proofs of 52 declarations. One used the actual providers and the other used abstract inputs. The check of the Gaussian lift rejected 13 changes to its inputs.

We rebuilt 1,574 distinct modules in three overlapping passes. The first pass rebuilt 970 modules through the Gaussian lift, before a change notice was added to `Dusk.Round`. The second rebuilt 430 modules, including that file, the changes in pull requests 805–810 and their direct importers. The third rebuilt 237 modules, including all 13 surviving files changed in pull requests 811–815, `Join.Part24` and `WeakBSD`. We checked the hashes of the cached dependencies and reused some indirect callers. This was a focused rebuild.

On the tree through [886c9455](https://github.com/1337isnot1337/bsd-further/commit/886c945526e86e28f79f71030ba91cdef39ec4f9) we checked 1,477 distinct declarations and 95 external examples. The examples include two applications of the chart providers, a graph with three identical frames and a tropical estimate for multiplying by a bounded factor.

A fourth pass on the tree matching [7093d27c](https://github.com/1337isnot1337/bsd-further/commit/7093d27c95ec24748244b0a2a49317d0f1c04436) rebuilt 84 modules. These included every downstream caller of the changes in pull requests 816–818 and 821–823. For the Weierstrass proof in pull request 820, we rebuilt its module and two levels of importers. The four passes covered 1,619 distinct modules. Lean checked another 32 named results, the full weak BSD statement and both Join comparisons.

The project-wide axiom scan at that time covered [ed1c6ebc](https://github.com/1337isnot1337/bsd-further/commit/ed1c6ebcbbf3082908fa1c0c28edefd5b9f7367a). We did not run an independent comparison for [7093d27c](https://github.com/1337isnot1337/bsd-further/commit/7093d27c95ec24748244b0a2a49317d0f1c04436).

### Project-wide check at ed1c6ebc

The sources in the project-wide check matched [ed1c6ebc](https://github.com/1337isnot1337/bsd-further/commit/ed1c6ebcbbf3082908fa1c0c28edefd5b9f7367a). Across incremental builds we compiled 12,485 modules and reused 854 from the [previous build](https://github.com/1337isnot1337/bsd-further/actions/runs/51444976596). We checked source stamps, public signatures and both public and private object hashes for all 13,339 reachable modules. Lean’s module headers confirmed all 35,596 distinct direct import edges between project modules.

Lean checked the statement of `weakBSD` and reported only `propext`, `Classical.choice` and `Quot.sound`. We checked 1351 declarations by name and scanned all 388,543 safe declaration entries in the project, including 255,388 theorem entries. None used any other axioms. Both Join comparisons matched 52 expanded types and proofs through `ShortRank`, once with the actual inputs and once with abstract inputs. The construction calls `C04.Join.exists_supply` directly. Its inputs pass through `Join.C04.Construction`. No independent comparison completed for this revision. The previous comparison covered [fd534782](https://github.com/1337isnot1337/bsd-further/commit/fd5347821c0f9899e337c784f84dd8e1d86f8040). A later attempt at [1778a6dc](https://github.com/1337isnot1337/bsd-further/commit/1778a6dc09c8359b9d0db03ef43d4fa9cfe6c05c) stopped during the solution export.

Separate checks for the strong BSD notes passed on the examples supplied by mettavector. PARI/GP verified a [minus class of exact order five](https://github.com/1337isnot1337/bsd-further/pull/563). The 113 prime ideals of norm at most 500 generate a [cyclic subgroup of order ten](https://github.com/1337isnot1337/bsd-further/pull/565). The full class group and the [five-rank question](https://github.com/1337isnot1337/bsd-further/issues/566) remain open. We also reproduced the [finite torsor examples](https://github.com/1337isnot1337/bsd-further/pull/575) and the [numerical bound at `T = 955`](https://github.com/1337isnot1337/bsd-further/pull/576). The asymptotic frequency and the analytic generation argument lie outside these checks.

Cinna Davis and Claude Opus 5.6 enabled reuse of the [style linter](https://github.com/1337isnot1337/bsd-further/pull/595), [pre-commit hooks](https://github.com/1337isnot1337/bsd-further/pull/596) and [import counter](https://github.com/1337isnot1337/bsd-further/pull/597) across pull requests. OpenAI Codex and Cinna Davis [isolated the style test files](https://github.com/1337isnot1337/bsd-further/pull/600) so that a failed setup preserves existing directories. Claude Opus reviewed the cache changes. Each binary cache key includes its own workflow, so a change to its compiler download or checksum invalidates that cache. An earlier successful run on [PR #603](https://github.com/1337isnot1337/bsd-further/pull/603) restored all three caches for [formatting](https://github.com/1337isnot1337/bsd-further/actions/runs/51733351139), [style](https://github.com/1337isnot1337/bsd-further/actions/runs/51733351147) and [imports](https://github.com/1337isnot1337/bsd-further/actions/runs/51733351153).

### Earlier checks

The counts and gaps below describe the revisions tested at the time.

The [combined build](https://github.com/1337isnot1337/bsd-further/actions/runs/51031467491) used the same proof sources as 77d51c67 and reused cached dependencies. Local checks matched the source stamps, public signatures, and public and private object hashes for all 13,520 reachable modules. For `weakBSD`, Lean reported only `propext`, `Classical.choice` and `Quot.sound`. Both Join checks matched 75 expanded types and proofs. One used the actual inputs and one used abstract inputs. These checks do not include the independent upstream comparator.

The [build for d26d5f85](https://github.com/1337isnot1337/bsd-further/actions/runs/51003176244) and the [build for 6cc70ba7](https://github.com/1337isnot1337/bsd-further/actions/runs/51006840607) tested the same proof sources as the two merges. Both used cached dependencies. Local checks matched the source stamps and the public and private object hashes for all 13,522 reachable modules at each revision. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for `weakBSD`. The Join check matched 75 expanded types and proofs with the actual inputs and again with abstract inputs. These checks do not include the independent upstream comparator.

The [Lean check](https://github.com/1337isnot1337/bsd-further/actions/runs/50731854306/job/156554667894) for [PR #315](https://github.com/1337isnot1337/bsd-further/pull/315) covered all 13,622 modules at [c8416ebc](https://github.com/1337isnot1337/bsd-further/commit/c8416ebcdb62d6f7e8574ac95ab25c368a651442). It compiled 842 modules and reused 12,780 matching results. The build kept all 2,978 edited files. Lean checked the conclusion of `WeierstrassCurve.Affine.Rat.weakBSD` and found no axioms outside `propext`, `Classical.choice` and `Quot.sound`.

At [a36f996f](https://github.com/1337isnot1337/bsd-further/commit/a36f996fe25217134325c785534329869bf78707), after [PR #224](https://github.com/1337isnot1337/bsd-further/pull/224), the [Lean build](https://github.com/1337isnot1337/bsd-further/actions/runs/50699502548/job/156474635267) covered all 13,665 project modules. It compiled 12,115 and reused 1,550 matching results. Lean checked the statement of `WeierstrassCurve.Affine.Rat.weakBSD` and reported only `propext`, `Classical.choice` and `Quot.sound`.

At [98fdc3b8](https://github.com/1337isnot1337/bsd-further/commit/98fdc3b8f17e96510082eceb8211b566833289e7), the [Lean check](https://github.com/1337isnot1337/bsd-further/actions/runs/50693558103/job/156430143303) verified all 13,678 modules, including the shared cost argument from [PR #4](https://github.com/1337isnot1337/bsd-further/pull/4). The theorem `WeierstrassCurve.Affine.Rat.weakBSD` used only `propext`, `Classical.choice` and `Quot.sound`.

At [d28fc4c4](https://github.com/1337isnot1337/bsd-further/commit/d28fc4c4eb7122bf98d0dabb381e32166e69471c), the [Lean build](https://github.com/1337isnot1337/bsd-further/actions/runs/50665788213/job/156367568744) produced valid objects for all 13,753 modules. The final job reused those objects to check `WeierstrassCurve.Affine.Rat.weakBSD`. Lean reported only `propext`, `Classical.choice` and `Quot.sound`. Two optional analysis steps lacked the scripts for the reference graph and duplicate theorem search.

The independent comparison at [fd534782](https://github.com/1337isnot1337/bsd-further/commit/fd5347821c0f9899e337c784f84dd8e1d86f8040) matched the exported proof to the challenge. Lean’s default kernel accepted it. The unproved declaration in the separate comparator challenge is the original specification. It is never imported by the solution.

The local checks used the pinned Lean compiler directly with cached Mathlib artifacts. Lake resolved the target and sample imports with local package overrides. The clean Lake build commands below describe reproduction, and were not run end to end.

* `scripts/check-endpoint.sh` makes modularity and rank equality on a short model explicit hypotheses. The deduction constructs the short model, compares its traces with the local polynomials and transfers rank once. It uses the continuation and prime-power lemmas. This conditional check leaves the two hypotheses to the full proof.
* The Join wiring check compared the expanded types and proof terms of 78 declarations in Lean. It follows the shared rotation and ramp law through the provider of `ShortRank`. The check uses abstract signatures for the providers. It cannot verify their proofs.
* `checks/RankBound.lean` reports the axioms of `arithmetic_of_window`, `elliptic_difference` and `Window.LargeBounds.rank_le`. The first takes the zeta bound and cell tests as hypotheses. The second expresses the trace kernel as a constant plus a forward difference. The third averages over a finite grid to bound the number of independent points.
* The arithmetic replay checked the 30 modules needed by Lamp, Cusp and Shoal, exercising 183 tactic calls. Six more identities from Endgame, Grotto and Turn passed in isolation. Those three entire modules were outside the replay. The seven sampled arithmetic declarations and six identities reported only propext, Classical.choice and Quot.sound.

* The 137-module dependency graph of logChebot compiled. All six axiom checks in the prime density test passed. The shared Rankin bound passed the two application tests and three axiom checks.
* The scalar estimate, triangular window bound and continuation equation passed Lean. The shared tensor rate conversion and width formula passed with the same three axioms. The price restriction and pointwise estimate were tested with parts of their inputs supplied as hypotheses. Their complete integration remains unchecked.
* Lean checked both tropical solvers through their shared certificate code, the general grid proof and the local tensor argument. It also checked the Fricke transform and its callers through the score formula. The revised local model passed focused checks. Two lemmas about the reduction at a prime were tested with an existing bad-reduction lemma as a hypothesis.
* Two static passes (845972b5 and 81919fa4) removed 2,434 lemmas. Each name occurred only in its own declaration. Lean parsed every removed declaration as one command. The passes excluded attributed declarations. After 1,095 new source notices the net saving was 10,752 lines. This check cannot detect a use through a dynamically constructed name.
* A follow-up scan after the earlier cuts removed 236 further unreferenced declarations. Lean parsed them individually. The import headers stayed unchanged, so the count uses the previous list of reachable modules. Downstream elaboration remains unchecked.
* A scan of the remaining source identified 285 further unreferenced lemmas. Each deletion parsed as one declaration, including any attached documentation. The final name searches covered the entire solution, tests and scripts. No imports changed.
* An earlier version used the upper bound to prove nonvanishing for the given L-function to the right of the critical line. The lower argument uses the functional equation for the chosen Mellin transform. This removes an extra argument for arbitrary completions. Lean checked the two analytic arguments and the conditional endpoint.
* For this batch Lean parsed 549 deletions as single declarations and confirmed all 36,924 distinct local import edges. Each name was absent from the rest of its module, all transitive importers, tests and scripts. Other modules can still use unrelated lemmas of the same name. This is a static check.
* The rectangular argument uses subadditivity across columns and the average entropy and price of a block. Dropping the unused single-column argument freed four more modules. The revised Mark, Shard and Capacity passed Lean together with selected dependencies. The entire chain of importers remains to be checked.
* The Mellin proof now combines the exponential and gamma derivatives with a single product rule. Lean checked the three revised modules and the Hasse–Weil bound using cached imports.
* The generator comparison interface no longer asks for a bound for arbitrary sums of local maps. This drops a factorial estimate. Lean checked Sum and GetsAPI in isolation. The implementation and its users still need a joint replay.
* A dual ticket gives four bounded tables. Applying lattice transference to their columns yields the crossing rule directly and eliminates 22 modules. Lean checked the complete replacement in Square with its real imports. The axiom report on TensorPrice.of_estimates listed only propext, Classical.choice and Quot.sound. The final assembly with all diagonal estimates remains unchecked.
* Both remaining applications of transference use the real theorem. Lean checked the revised declaration and proof modules. This removes a separate argument for complex periods.
* Only translation invariance is needed from the nonarchimedean law. It follows by applying the score identity at each price. This drops the separate strip bound and 31 modules. Lean checked the new derivation and the revised interfaces together with the generator imports. The remaining volume implementation and its users still need a replay.
* The complex and nonarchimedean coefficient estimates now share a finite Fourier argument. Lean checked the common theorem and both specializations with warnings treated as errors. The checks reported only the three standard axioms. The two complete caller files have yet to be replayed.
* The box construction needs only positive dimension. Lowering the induction threshold lets the proof take a line as its base case. This revision still obtains the line by restricting a plane. Lean checked the induction and restriction with the actual price definitions and a simplified model of the scale hypotheses.
* The only law used for these volume estimates is a point mass. Evaluation at that price eliminates the bounded-function and continuity arguments. Lean checked the interfaces and selected volume identities. Several inequality checks used the underlying price bounds as hypotheses.
* A pigeonhole argument gives an edge of positive length. Rescaling segments through its endpoints and taking a limit gives the real line. Induction now gives all finite dimensions without constructing a plane separately. This supersedes the lattice argument in c436bbb0. Lean checked the new line proof and the price laws and reported only the three standard axioms. [Line.lean](checks/Line.lean) states the remaining hypothesis explicitly. For every field embedded in ℂ, the distance of each price must satisfy the wire laws.
* The modularity argument uses the kernel, trace and determinant. Embedding the coefficients in the complex numbers preserves all three, so the proof can omit conjugation to a unitary representation. Lean checked Silk and Might and the changed constructor in Fern. The rest of Fern was outside the test.
* The remaining clients use the flat law, the price correspondence and the convexity bound. Removing the recession and planar profile results drops nine modules. Lean checked the revised price interface. The other removals were checked against the import graph and callers.
* Lean parsed each of the 220 deleted lemmas as a single declaration. We checked the names against every transitive importer and the tests. These are static checks. The callers still need to be elaborated.
* The supplied finite place labels already give the required conclusion. Lean checked the three revised modules. The statements about places, the posting rule and its norm formula reported the three standard axioms.
* The line argument needs the squared distance estimate alone. The sector argument now proves that estimate directly. The extension theorem handles the unmarked metrics used here. Lean checked all four modified files as well as the realization and geodesic arguments with cached dependencies.
* The coupling proof fixes one coordinate, applies induction on the others and increases a shift until the two bounds agree up to an arbitrary error. The contributor checked the new proof in Lean and reported the three standard axioms.
* The proof now uses Mathlib induction on tensor products directly. The contributor checked the imports and four caller modules in Lean. The remaining callers have not yet been replayed.
* The contributor compiled Bessel, Poisson, Lattice, Point and Theta in order against cached dependencies. The four checked declarations used only the three permitted axioms.
* Lean checked the exact mask, triangle, Gaussian tie and width arguments together and tested the two applications with the flat and joint width laws supplied as hypotheses. The five axiom checks found only the three permitted axioms. Integration is still in progress.
* The contributor compiled Density and tested the three arguments from its caller in isolation. The ideal evaluation used only the three permitted axioms. The whole caller still needs a replay.
* Lean checked the conversion to logarithmic prices with the existing flat equality as a hypothesis. The axiom check showed only the standard three. The new import for the shared expansion and downstream users still need a replay.

* [Assembly.lean](checks/Assembly.lean) checks that the assembled proof gives a price whose distance is the Euclidean metric in every positive dimension. It supplies no extra hypotheses about the wire laws or the induction step. It checks the axioms of both `flat` and the base case `Laws.line` against the same list as `weakBSD`.
* The new proof uses a mask on shared labels. Lean checked the submodularity proof in isolation and compiled the label price conversion and both checks in checks/Rates.lean. The full flat law and its callers still need a replay.
* Both pricing arguments now use a finite height inequality directly. A combined Lean test checked Anchor.balance, Barrier.obstruction and Seed.done with the existing width bounds supplied as hypotheses. All three used only the permitted axioms. The production imports and remaining consumers still need verification.
* A dual basis replaces the general construction of frames on covers. The contributor compiled the new theorem and its full caller MCurveGalois with cached dependencies. The theorem uses only the three permitted axioms.
* Only the weighted prime estimate and the locally uniform limit are needed. The contributor compiled both edited modules and their two direct callers against cached dependencies.
* The contributor compiled both score and width interfaces and checked the four proof bodies together with their dependencies. The pullback theorem used only the three permitted axioms. The previous reductions also passed full module checks for Triangle, FlatLaw and Convert before the score update.
* The argument needs the same factor of length one on both sides, which preserves the gap. Lean checked the gap calculation with abstract inputs. The restriction and alignment changes have a source-level usage audit only. The complete modules still need a replay.
* In [PR #5](https://github.com/1337isnot1337/bsd-further/pull/5), [aggie7375](https://github.com/aggie7375) chose a minimal finite set whose weighted prime sum exceeds the threshold. Removing any one term bounds the excess by one. The full SmallPolynomial module passed Lean and exists_many used only the three permitted axioms.
* In [PR #6](https://github.com/1337isnot1337/bsd-further/pull/6), [aggie7375](https://github.com/aggie7375) kept both error terms over a common denominator until the limit step. Lean checked Triangle and its direct caller FlatLaw. Both Triple.tri and WidthConvex.flat used only the three permitted axioms.
* The prime number theorem already gives enough primes in a single log interval for three to share an integral trace and a phase ball. This removes the separate summability argument. Lean checked the changed Triple module and its Density caller with cached dependencies. Both axiom checks passed.
* Removed 36 unused lemmas and two unused fields of Drum.Primitives, including their exports and proofs. Lean parsed the affected declarations and the reference audit found no consumers. The changed C14 modules still need elaboration.
* The composite now follows by cancelling two successive extensions of scalars. The linearization acts on pure tensors by definition. Lean checked the complete IsBC module with the pinned Mathlib cache.
* The trivial character gives the zeta moment from the existing ideal sum. Two modules of independent Euler product machinery disappear. Lean checked the twelve retained changed modules and five callers, including Poisson and Xi, with cached dependencies.
* In [PR #10](https://github.com/1337isnot1337/bsd-further/pull/10), [EpsilonPhoenix](https://github.com/EpsilonPhoenix) derived the principal minor formula directly from two Mathlib determinant identities. The separate Compound module is gone. We compiled Fermion and checked the axioms of its 22 public theorems. The contributor also built Energy and Wick.
* [PR #9](https://github.com/1337isnot1337/bsd-further/pull/9) by [aggie7375](https://github.com/aggie7375) removed seven modules. The admissible tower already provides the two factors needed for each flip. The contributor rebuilt Gaussian.Focus and reported only the three permitted axioms for Dup.factor, Gaussian.upgrade and Focus.api. The merged import graph passed our checks.
* In [PR #11](https://github.com/1337isnot1337/bsd-further/pull/11), [EpsilonPhoenix](https://github.com/EpsilonPhoenix) used the membership proofs in Finset.attach to apply the Mathlib sum lemma directly. Lean checked SectionEval, and the axiom checks for sum and decompose passed.
* In [PR #14](https://github.com/1337isnot1337/bsd-further/pull/14), [EpsilonPhoenix](https://github.com/EpsilonPhoenix) counted the tuples that miss at least one event. Any remaining tuple gives a hitting set. Lean checked Graph and five axiom reports, including greedy and Web.exists_hits.
* In [PR #15](https://github.com/1337isnot1337/bsd-further/pull/15), EpsilonPhoenix used Mathlib’s translation rule for right-hand neighborhoods. Lean checked Dini. Upper.slope and Upper.segment use only the three permitted axioms.
* In [PR #12](https://github.com/1337isnot1337/bsd-further/pull/12), [aggie7375](https://github.com/aggie7375) used a common transcendence basis to compare two number field embeddings. Sampling the norm of a modular form at level one also gave a shorter proof of finite dimensionality. The contributor reported a focused build of the changed modules and their direct callers. We checked extend_embedding separately with the file’s Mathlib imports. It used only the three permitted axioms.
* Lean checked the nine revised modules in 90bf3a18. The sphere argument projects each open hemisphere onto a hyperplane and recovers points by normalization. The Laplace proof shares a polynomial approximation lemma with the zeta proof. A permutation of the source realizes the existing maximal coupling, so Empirical and Mismatch are gone. The 26 modules downstream of Couple were checked for references only.
* [PR #16](https://github.com/1337isnot1337/bsd-further/pull/16) by [EpsilonPhoenix](https://github.com/EpsilonPhoenix) removed two files that only forwarded imports and a third that proved Striped.via_mask. We checked the imports and found no remaining references to the lemma. The builds of Ashore and Veil remain open.
* In [PR #17](https://github.com/1337isnot1337/bsd-further/pull/17), EpsilonPhoenix specialized the general graph witnesses to ordinary powers. The contributor reported that 16 modules compiled and ten axiom checks passed. The merged import graph passed our check.
* In [PR #18](https://github.com/1337isnot1337/bsd-further/pull/18), [EpsilonPhoenix](https://github.com/EpsilonPhoenix) computed the tape price from the two taps and the base using scalar_eq. That argument removed 18 modules. The contributor reported successful builds through PanelProof and eight axiom checks.
* EpsilonPhoenix shared the extension argument for generators in [PR #19](https://github.com/1337isnot1337/bsd-further/pull/19) and the two balance proofs in [PR #20](https://github.com/1337isnot1337/bsd-further/pull/20). The contributor reported builds of both extension proofs and their direct callers, then 14 modules for the balance change.
* Lean checked Rigidity, both revised Laurent series modules, TaylorSeries and Partition. That version of the parallelogram proof tested derivatives of the norm on the two diagonals. The Laurent series proof uses Mathlib’s criterion for a Hahn series to be a unit. Numbering the elements of each bucket lets permutations act on the bucket labels alone.
* Eleven modules contained only public imports and comments. We expanded the imports in place and compared all 20 callers against that expansion. This saved 14 lines and added 508 bytes, including the source notices. No proof bodies changed.
* The split identity gives the height of a GHZ tensor directly. Nonnegativity follows from the width and the cost constant, so the intermediate rate comparison is gone. A clean Lake build of Parity.Sublinear and Score.Direct passed. In a separate local build, Price.fold, Price.sc_direct and ExactPrice.height_ghz used only the three permitted axioms.
* Cadence and Embers now share the Mellin transform calculation for a Fourier expansion. Mathlib supplies differentiability of the completed L-function in both weights. Lean checked the two modules in sequence.
* In [PR #21](https://github.com/1337isnot1337/bsd-further/pull/21), EpsilonPhoenix removed 55 unused lemmas from Loc.Window and Price.View.Basic. The contributor reported rebuilding both modules and their direct callers.
* Every use of the Prism kernel had q = 0. In [PR #26](https://github.com/1337isnot1337/bsd-further/pull/26), EpsilonPhoenix summed the geometric series for that case and integrated the resulting density directly. This also removed the last two Mask modules left over from #18.
* For nested nonempty sets, the smaller set gains at least as much width when we add the same point to both. If the point already belongs to the larger set, monotonicity suffices. Otherwise the claim follows from submodularity of the label price. This removes the detour through Screen.Margin and Screen.Chart.
* In the compactness proof the field and absolute value stay fixed. Each price law passes to the limit coordinate by coordinate. This saves 196 lines. The remaining 546 lines came from the unused polygon proof and estimates in Separation and TPM.Basic. Lean checked all five edited modules with cached dependencies.
* The zeta proof now uses the Hadamard product from HeckeWeil.E1, counting zeros with their multiplicities. Lean checked seven modules through Energy.Zeta and DES.Wave. The axiom reports for packet_card, partial_limit, explicit, Scalar.bound and reflect_z contained only the three permitted axioms. In the capacity proof, applying expBot to the existing quoteVal gives the required valuation. Nine modules through TPM.Resource passed a separate check.
* The callers in Tape.ImageRate and Tape.BetaLower use three of the 58 results in MapAPI. In [PR #27](https://github.com/1337isnot1337/bsd-further/pull/27), EpsilonPhoenix kept those three and removed four modules. The contributor reported six successful module builds and checked the axioms of mapAPI and integralAPI.
* An earlier deletion in 871e428e broke HMeasure. The Shadow metaprogram looks up `opackOn_rep` by name. Restoring the original nine lines fixed the twelve missing-constant errors. Lean then checked Opack, HMeasure, HPerm and Tape.
* The tensor price proof now uses the growth bound directly, and the finite-place argument uses Mathlib’s completions. The q-Pochhammer proof recovers interior values by the Cauchy integral. In the elliptic curve calculations, clearing denominators replaced the Laurent polynomial tactic. These changes and the smaller cuts in 21085ebf saved 4,741 lines. Focused checks included 34 price modules and the elliptic curve identities. The full proof still needs a joint build.
* [PR #30](https://github.com/1337isnot1337/bsd-further/pull/30) by EpsilonPhoenix removed 57 unused lemmas. The place-value rewrite had already removed ten of them. The other 47 saved 217 lines across Grid.SPD and three matrix modules. The contributor reported builds of the edited modules and callers.
* At 371cb8cd a Lake build of the changed arguments and selected callers passed, including TPM.Capacity, Sep.PanelProof, Gaussian.Focus, Comparison, Partition, Embers and both elliptic curve expansion modules. The call to Gaussian.Focus.api used in Join also compiled. All 22 axiom reports at this revision used only `propext`, `Classical.choice` and `Quot.sound`. Later changes to these dependencies have separate focused checks.
* After 74611cf8 removed the import of Cube.Plane, Cube.Base lost the lemmas for distances along an affine line. Lean checked Cube.Base after we imported Mathlib.Analysis.Normed.Affine.AddTorsor directly.
* In [PR #33](https://github.com/1337isnot1337/bsd-further/pull/33), [AntDX316](https://github.com/AntDX316) took the supremum over the finite set of placements and used convexity to obtain each tap. The same PR repaired callers in Padding, Song, TPM.Seed, the permutation estimates and Join. The contributor reported a successful incremental build of WeakBSD and a three-axiom endpoint check on e3ca2442, based on 70a78b29. That build predates the later changes on main. We updated the comparison script for the renamed Haar trace helper. Its abstract wiring check passed for 253 declarations.
* The only caller of the wire estimate uses the cold tariff over ℚ at unit scale and zero offsets. In [PR #32](https://github.com/1337isnot1337/bsd-further/pull/32), EpsilonPhoenix specialized the proof to those parameters. The contributor reported builds through PanelProof and three axiom checks. The combined source passed the import check. The full theorem on this revision and the independent comparator remain unchecked.
* EpsilonPhoenix removed unused fields and helpers from the Hecke–Weil interfaces in [PR #35](https://github.com/1337isnot1337/bsd-further/pull/35). In [PR #37](https://github.com/1337isnot1337/bsd-further/pull/37) they traced the callers of the capacitor and refraction constructions and kept only the arguments those callers use. They reported builds of 24 and nine targets respectively. The axiom checks on the image, map and integral proofs in #35 returned only the three permitted axioms.
* At b76a93a9, the price argument applies the finite grid estimate with zero error to get joint convexity. Wire prices now use the same crossing proof as the rank argument. Polynomial identities use paired evaluations and Lean’s ring reasoning. The tensor and arithmetic changes passed focused checks, including a 150-module build through Capacity on ebcae7b3. The checks for Caption and two Endgame calculations used isolated tests. The combined source passed the import check.
* The crossing proof needs a positive growth rate for the logarithm of the state count. It never uses the value of that rate. In [Energy](OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Energy.lean), placing the occupied modes of each input in a separate residue class gives a lower bound on growth. A finite generating function gives the upper bound. We round three energies and recover the fourth by reflection. Lean checked the dimension theorem and [its caller](OAI/NumberTheory/RankCircuits/PriceGeometry/Crossing.lean). Both axiom reports list only the three permitted axioms. The sparse grid now uses the same exterior decomposition in both segment arguments. The combined import check passed.
* [PR #41](https://github.com/1337isnot1337/bsd-further/pull/41) shortened local proofs across 82 files. The files match the [successful build](https://github.com/1337isnot1337/bsd-further/actions/runs/50594059851). In [PR #42](https://github.com/1337isnot1337/bsd-further/pull/42), kdreagle removed 97 unused tensor lemmas. They reported builds of 39 targets and checked the axioms of 530 retained theorems.
* orda-aska pruned unused lemmas about [intervals](https://github.com/1337isnot1337/bsd-further/pull/43), [profiles](https://github.com/1337isnot1337/bsd-further/pull/44), [atlases](https://github.com/1337isnot1337/bsd-further/pull/45) and [tray products](https://github.com/1337isnot1337/bsd-further/pull/46). They reported successful builds of each edited file and its direct callers. The matching argument now handles zero copies, so the proof of balance can use it directly. At that revision the norm identity followed by density from the estimate at differentiability points. These changes passed focused Lean checks and the combined import check.
* In [PR #38](https://github.com/1337isnot1337/bsd-further/pull/38), aksbhaskar changed the conditional endpoint check to inspect the theorem’s axioms directly. It rejected a test with an extra axiom even when a clean report appeared first. The generated theorem passed with the three permitted axioms after rebuilding the arithmetic and continuation dependencies. It still takes modularity and both rank inputs as hypotheses. [PR #39](https://github.com/1337isnot1337/bsd-further/pull/39) fixed the counter’s option parsing. The list of reachable files matched the tracked sources.
* [PR #47](https://github.com/1337isnot1337/bsd-further/pull/47) removed eight unused lemmas about measure tails. orda-aska reported Lean builds of the file and all 13 direct callers. The import check passed.
* The midpoint proof now uses the limit of the folding process. The complex tent transform follows from the real ramp transform by analytic continuation. Two clock readings suffice for the fee estimate. Focused Lean checks passed, including the clock argument through ResetProof.
* The upper rank argument only needs infinitely many rotations. A finite group would force the identity to occur and give a rational square root of a prime. The lower bound still uses the Rankin estimate. The Haar and moment proofs passed Lean, and the abstract comparison covered 253 declarations. The revised C07 and lower bound still need a joint build.
* [The build at 3968add4](https://github.com/1337isnot1337/bsd-further/actions/runs/50594011357) caught a missing import for the affine distance formulas in Flats.Euc.Parallel. The formulas are imported directly at de761c67.
* At bdc77f2f, submodularity bounds a price increment directly. The quarter bound uses the square of the element supplied by the outside condition. The focused checks covered the tensor price argument through its application in TPM and the quarter bound through Center. The seven axiom reports used only the three permitted axioms.
* [The focused rebuild](https://github.com/1337isnot1337/bsd-further/actions/runs/50597651900) passed for Parallel, Beacon, Orientation and Flats.Proof with the affine import on top of 3968add4. The edited file matches de761c67.
* The Prism proof now compares the price of a finite box with its sector price in both directions. The two Bose measures agree on single hinges, so the rank proof’s thermal formula applies to each wire. This removes 15 modules and 2,931 lines. Lean checked the price conversion, the shared formula and the eight wire modules through `Wire.Conclusion` with the removed files absent. The import check passed on the merged sources.
* The forecast now supplies just the box and optimality estimate used by its callers. The inertia argument reuses the one-step cyclotomic lift from the prime-density proof. The contributor reported focused Lean checks through `Fired` and `Backpost.Fulfill`, builds of `Scouts`, `Swoop` and `ChebotProof`, and two axiom checks. The merged import graph contains one fewer module and 61 fewer lines.
* [The build at fd534782](https://github.com/1337isnot1337/bsd-further/actions/runs/50598656643) compiled the proof. A local check matched the source and object hashes for all 13,980 reachable modules and ran `checks/Proof.lean` against those objects. The theorem gave the stated equality with only `propext`, `Classical.choice` and `Quot.sound`. We compiled the challenge separately and ran the upstream comparator’s `safeExport` and `verifyMatch` on the compiled objects. The exports matched and Lean’s default kernel accepted the solution. The comparison took 82 minutes. This run used comparator v4.34.0 and skipped the command-line tool’s `safeLakeBuild` step. It covers fd534782 only.
* Using the sector price bounds directly removed five modules and 937 lines. The focused Lean build covered 19 modules through Wire.Conclusion and PanelProof. TeranUpchurch removed unused slope lemmas in [PR #52](https://github.com/1337isnot1337/bsd-further/pull/52) and used GradeAPI directly in [PR #53](https://github.com/1337isnot1337/bsd-further/pull/53). The contributor reported focused Lean builds. The combined import check counted 2,023 fewer lines across the three changes.
* At d4f25ce4 the affine bounds come from integrating the radial Bose density in three dimensions. This removes the separate piecewise linear construction and saves 644 lines across the proof. The focused Lean build reached Wire.Conclusion. It used the earlier ScoreSector dependency. The combined source passed the import check.
* The region and pencil arguments now require 58 and 19 laws respectively. Lean checked the two smaller interfaces, their implementations and the direct callers. The region proof used only the three permitted axioms. The local matrix proofs also passed Lean through Vessel.Carry. TeranUpchurch removed 63 unused theorems in [PR #55](https://github.com/1337isnot1337/bsd-further/pull/55) and reported focused builds of the affected modules and their immediate callers. The combined import check counted 877 fewer lines.
* Reweighting the Rayleigh variable in the Gaussian mixture gives the transverse moment bound directly. This removed two modules and 281 lines. The eight-module Lean check reached Wire.Conclusion. In [PR #56](https://github.com/1337isnot1337/bsd-further/pull/56), TeranUpchurch removed three unused modules and moved the remaining layered equality argument into BlockAlgebra. The contributor reported focused builds and an axiom check on BlockSystem.pair_eq. The combined import check counted six fewer modules and 486 fewer lines.
* At 716b6a45 the lower bound gets nonvanishing from the collision estimate. The upper bound now tests positive ranks only. Both use the same modular form and local polynomials. This removes 23 modules and 1,694 lines. With cached dependencies, Lean checked the changed modules through weakBSD, the explicit conclusion in checks/Proof.lean and the deduction from the three inputs. All 11 axiom reports contained only propext, Classical.choice and Quot.sound. These checks used the patch on 9c5d3743. On the merged source, the import check passed and the wiring check compared 253 declarations. A clean joint build remains open.
* The division tower uses the x and z sections to form a pencil. Its callers never use the y section or its equation, so the construction now supplies just x and z. Lean checked the 42 tower modules and 32 direct callers of the changed files. The height and transverse arguments also drop unused constructions for ultraproduct costs, extension of embeddings and decoding. Lean checked 31 modules across those two changes. These were focused builds with cached imports. The combined import check counted three fewer modules and 730 fewer lines.
* At 8608f1c1 the modularity proof applies the holomorphicity and dihedral theta theorems directly. The restriction proof cancels a common nonzero multiplier and handles zero separately. We also removed unused lens products and transport laws and applied Mathlib’s convergence theorem to the tail of the block averages. Focused Lean checks with cached imports covered the modularity theorem, restriction service, packet construction, lens users and block averages. The import check found all tracked modules reachable.
* At d9cd7611 the two rank proofs use the same uniform estimate for the prime kernel. Using cached imports, Lean rebuilt 44 modules and then 17 in a follow-up run. Both runs reached the weak BSD theorem and checked its statement and three permitted axioms. Both assembly comparisons passed for all 80 declarations, first with abstract signatures and then with the imported providers. A joint build is still pending.
* Through 27515f86, Lean checked 62 clients of the degree calculation, 17 modules through the modularity proof, ten modules using the ultrametric bound and seven through the tagged row sum. The two Hecke identities now use the same tuple of eigenvalues. The Gibbs calculation averages over the rows directly. The phase and geometric test checks also reported only the three permitted axioms. These were focused runs with cached imports.
* Through 88cca034, the lane construction passed 15 focused Lean checks and the flag changes passed six. The rank argument now uses a single phase and jitter. The splitting proof takes its four inputs directly, removing eight modules. Both assembly checks compared 80 expanded declarations. Lean rebuilt the assembly and the weak BSD theorem with cached dependencies for that change, then checked the statement and reported only `propext`, `Classical.choice` and `Quot.sound`. The changes still need a joint build.
* Through f0c23446, Lean checked the new Wick expansion and three downstream modules. The crossing identity uses only the three permitted axioms. The flag integral, integral box, radial restriction and pencil kernel changes passed focused checks. The last of these reached the Join assembly. Both palette descent modules passed with the two old nearest point modules excluded.
* The 59 local checks for [#60](https://github.com/1337isnot1337/bsd-further/pull/60) passed. The first 16 ran with the deleted modules still in the cache. No source in that run imported them directly. For [#61](https://github.com/1337isnot1337/bsd-further/pull/61) and [#62](https://github.com/1337isnot1337/bsd-further/pull/62) I checked the changed modules and callers locally. For [#63](https://github.com/1337isnot1337/bsd-further/pull/63) and [#64](https://github.com/1337isnot1337/bsd-further/pull/64) I reviewed the removals against the proof dependencies and the contributors’ build reports. A joint build of these changes is still pending.
* Through 06acbb3d, the reachability check counted 18 fewer modules and 2,481 fewer lines than 7e63da97. This includes #67, #68 and #70. Focused Lean checks covered the volume law, rank signs and their tour caller, stack prices, wire comparisons, maximal bids and ticket exposure. The induction on positive dimensions and the upper endpoint bound each reached the Join assembly with cached dependencies. The [scale change](https://github.com/1337isnot1337/bsd-further/actions/runs/50608685337) passed a 1,468-module check. That run left 99 downstream modules unchecked. The [tropical parsers](https://github.com/1337isnot1337/bsd-further/actions/runs/50610583134) passed a check through their immediate importers. A joint build remains open.
* Through 31824f9a, the import check found one fewer module and 709 fewer lines. In [#71](https://github.com/1337isnot1337/bsd-further/pull/71), the contributor reported two Lean passes for each of the 91 edited modules. The combined principal minor proof and its four clients passed locally. Lean reported only the three allowed axioms for the Laurent crossing identity. Focused checks also passed for the clamped degree formula, Hessian, parity, the four surviving rank route modules and both local factorization modules.
* Through 7bd416b7, [#74](https://github.com/1337isnot1337/bsd-further/pull/74) removed 51 declarations. I found no uses outside the deleted proofs in the compiled reference graph. The contributor reported rebuilding 81 modules. Both weight raising arguments keep the seed level because the later bounds only constrain primes other than 3. Lean checked the changed modules and selected callers, including both weight raising paths, the determinant calculation and the prime selection argument.
* The capacity and binary matching changes passed focused Lean builds and a combined replay of the final theorem with cached dependencies. The comparison checked 80 expanded declarations against the adapted upstream statements and proof terms. The theorem used only `propext`, `Classical.choice` and `Quot.sound`. A joint rebuild and independent comparison of this revision are still pending.
* At f8dfba00, the real rank estimate tests the Gram inequality on preimages of an orthonormal basis of the column space. Seven modules and two axiom probes passed. The five-by-five determinant proof keeps its integer multiplier in the quotient and cancels it only after acting on the vector. Lean checked that proof and its use in the frame argument. For [#75](https://github.com/1337isnot1337/bsd-further/pull/75), the contributor reported compiling all 23 changed modules. I checked the declaration headers and reviewed the proof changes, including proofs inside definitions. The import count includes all three changes.
* Through eb6c8063, the interval score changes passed Lean in the seven edited modules and three C11 callers. The axiom checks covered the clamp, section product and section interval results. The Witt change removes unused fields and lemmas. A search of compiled references found no surviving callers of the 37 removed declarations and fields. PR #76 restores the freshness proof used by width recognition. A full rebuild is pending. A separate experiment removing unused declarations across the proof failed its first build and is excluded from these counts.
* At 4d530b1b the carpet construction extends the abelianization directly. The cone estimate uses the fee bound and the C10 and C11 arguments apply spectator stability and grid installation directly. These edits remove seven modules and 256 lines. The three imports restored in 9b792988 and their notices add six lines. Focused builds of the three reductions, their combined Join and the endpoint passed. The comparison checked 80 expanded declarations. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for the endpoint. This check reused compiled dependencies. The full rebuild and comparator remain open.
* At ecabb243 the shadowing argument uses the same optimizer for both segment estimates. This removes the separate conversion between the two optimizers. Lean checked the four edited modules and the four direct callers with cached dependencies. The split and palette results use only the three permitted axioms. The focused replay of all three logarithm imports at 9b792988 also passed.
* In [PR #79](https://github.com/1337isnot1337/bsd-further/pull/79), [kian1s](https://github.com/kian1s) simplified the row and column mask proofs. At 52e888d0 the propagation argument chooses the least positive width with a nonzero prefix under the budget. Any cheaper step of positive width would contradict minimality. Lean checked the propagation module and all three modules from the pull request against cached dependencies. The orthogonality proof passed after refreshing the region lemmas.
* Through d3507850, the graph proof uses its general scaling law and the post scores use degree formulas for sublattices. Lean checked four graph modules and three score modules with cached dependencies. The profile slot proof drops five fields with no callers in the earlier compiled proof. Both edited modules passed a focused replay.
* [ChaloupeMusic](https://github.com/ChaloupeMusic) restored the slide identity in [PR #82](https://github.com/1337isnot1337/bsd-further/pull/82). The contributor rebuilt the transverse proof and its caller in the stage construction. The totals include the restored lines.
* At c54aec5c, the pencil argument uses the rank and degree lemmas directly. The cohomology proof applies the base change and product theorems. Three more classes disappeared when the consumers began using the chart, score and energy proofs directly. The focused replays covered 21 pencil modules, 18 cohomology modules and 26 score modules. Both assembly checks compared 80 declarations and reported only the three permitted axioms for the final theorem. They reused compiled dependencies.
* At ff9e4834, the covariance sum reduces to its one possible nonzero term. The profile comparison uses the quotient of the ambient restriction directly. Lean checked the covariance module and five modules covering the quotient argument against cached dependencies.
* Through aa9500a9, [#87](https://github.com/1337isnot1337/bsd-further/pull/87) gets both measures from one separating functional. [#88](https://github.com/1337isnot1337/bsd-further/pull/88) distributes tensor products over the four matrix entries. The deleted label lemmas in [#90](https://github.com/1337isnot1337/bsd-further/pull/90) had no outside callers in the compiled reference graph. [#91](https://github.com/1337isnot1337/bsd-further/pull/91) uses Mathlib’s equivalence lemma at all three call sites. Moving a helper in [#89](https://github.com/1337isnot1337/bsd-further/pull/89) saves 28 imports in the Laplace calculation and adds five lines to the whole proof. All five contributions passed the import check. Their authors reported focused Lean checks. Seven modules passed a separate Lean check of the smaller packet transport interface.
* Through 8a7e5554, [#93](https://github.com/1337isnot1337/bsd-further/pull/93) imports the price shift lemmas directly and [#94](https://github.com/1337isnot1337/bsd-further/pull/94) removes 18 unused lemmas. Their authors checked the affected modules and callers. Lean also checked the tensor link change in seven modules and the emitter changes in 53 modules. The latter replay included Join and the final theorem against cached dependencies. The axiom check passed, as did 79 expanded declaration comparisons. The old integral interface no longer exists.
* On a separate branch, the [pruning build](https://github.com/1337isnot1337/bsd-further/actions/runs/50630766681) at [f211673e](https://github.com/1337isnot1337/bsd-further/commit/f211673e3c3be00cce97f00ca86a18c38dc912fd) checked 13,825 reachable modules, including 13,628 reused objects. Its final report shows zero failures and no objects built through errors. Lean reported only the three permitted axioms. That run predates the latest changes on main.
* [#95](https://github.com/1337isnot1337/bsd-further/pull/95) removed 17 lemmas in C03.Lit. The dependency graph showed no callers outside that set. TeranUpchurch reported focused Lean checks. Main lost 205 lines, 197 of which also occur in the separate pruning experiment.
* [ChaloupeMusic](https://github.com/ChaloupeMusic) found that the focused check at ecabb243 missed an indirect caller in C11.Palette.Dress. [#97](https://github.com/1337isnot1337/bsd-further/pull/97) passes through `Shadowing.cut` to retrieve regularity and degree. The contributor reported a successful Lake build of WeakBSD and a check of the three permitted axioms. The merged proof sources and build inputs match that branch. The comparison at fd534782 predates the field change.

## Reproduction

Run these from the checkout with its pinned toolchain. The first command needs only Lean. The focused checks need Mathlib. The wiring check expects the original OpenAI Lean directory in the environment variable `UPSTREAM_LEAN`.

```sh
lean --run checks/Closure.lean
lake exe cache get
scripts/check-endpoint.sh
lake build OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof
lake env lean checks/Density.lean
lake build OAI.NumberTheory.RankCircuits.LT.Outer.Center OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Atlas
lake env lean checks/Rankin.lean
lake build OAI.NumberTheory.RankCircuits.Analytic.HW
lake env lean checks/RankBound.lean
lake build OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
lake env lean checks/Rates.lean
lake build OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
lake env lean -DautoImplicit=false checks/Line.lean
lake build OAI.NumberTheory.HeckeWeil.Flats.Proof
lake env lean -DautoImplicit=false checks/Assembly.lean
lake build OAI.NumberTheory.RankCircuits.XL.EC.Lamp OAI.NumberTheory.RankCircuits.XL.EC.Cusp OAI.NumberTheory.RankCircuits.XL.EC.Shoal
lake env lean -DautoImplicit=false checks/Arithmetic.lean
lake env lean -DautoImplicit=false checks/Identities.lean
lake env tools/check_join.sh "$UPSTREAM_LEAN" --wiring
```

The full replay requires the complete graph. The comparator also needs the upstream comparator tools installed.

```sh
lake build OAI.NumberTheory.BSD.WeakBSD
lake env lean checks/Proof.lean
lake env tools/check_join.sh "$UPSTREAM_LEAN"
lake env comparator ComparatorChallenges/BSD.json
```
