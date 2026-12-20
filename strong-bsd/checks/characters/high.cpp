#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <gsl/gsl_sf_expint.h>
#include <vector>
using namespace std;
using R = long double;
const int B = 2000;
int sp[B + 1], a[B + 1], sq[B + 1];
int leg(int n, int p) {
  int y = 1, x = (n % p + p) % p;
  if (!x)
    return 0;
  for (int e = (p - 1) / 2; e; e >>= 1, x = int(1LL * x * x % p))
    if (e & 1)
      y = int(1LL * x * y % p);
  return y == 1 ? 1 : -1;
}
int chi(int d, int n) {
  int s = 1;
  while (n > 1) {
    int p = sp[n];
    s *= p == 2 ? ((abs(d) % 8 == 1 || abs(d) % 8 == 7) ? 1 : -1) : leg(d, p);
    n /= p;
  }
  return s;
}
int main() {
  for (int p = 2; p <= B; p++)
    if (!sp[p]) {
      for (int i = p; i <= B; i += p)
        if (!sp[i])
          sp[i] = p;
      if (p == 2) {
        a[2] = -2;
        continue;
      }
      fill(sq, sq + p, -1);
      sq[0] = 0;
      for (int i = 1; i <= p / 2; i++)
        sq[1LL * i * i % p] = 1;
      int t = 0;
      for (long long x = 0; x < p; x++)
        t -= sq[((4 * x * (x + 2) * (x - 1) + 1) % p + p) % p];
      a[p] = t;
    }
  a[1] = 1;
  for (int n = 2; n <= B; n++) {
    int p = sp[n];
    if (p == n)
      continue;
    a[n] = a[n / p] * a[p] -
           ((p != 389 && (n / p) % p == 0) ? p * a[n / p / p] : 0);
  }
  printf("a_2=%d a_3=%d a_389=%d\n", a[2], a[3], a[389]);
  const R pi = acosl(-1), alpha = sqrtl(389) / (2 * pi);
  for (int bins : {4096, 8192}) {
    printf("panels %d\n", bins);
    R M[11] = {}, lead[11] = {}, tail[11] = {}, sec[11] = {};
    for (int i = 0; i <= bins; i++) {
      R dv = 10.L / bins, v = i * dv, x = expl(v) / alpha, z = expl(-x);
      R w = 2 * (i == 0 || i == bins ? 1 : i % 2 ? 4 : 2) * dv / 3 * x;
      R f = 0;
      for (int k = min(B, int(76 / x) + 3); k >= 2; k--)
        f = (f + a[k]) * z;
      R p = 1;
      for (int j = 0; j < 11; j++) {
        R mass = w * z * v * v * p;
        lead[j] += mass;
        tail[j] += mass * f;
        sec[j] += mass * z * a[2];
        M[j] += mass * (1 + f);
        p = j == 0 ? v * v : p * p;
      }
    }
    R C = M[0] / 2;
    printf("C=%.16Lf\n", C);
    for (int j = 0; j <= 9; j++) {
      int n = j == 0 ? 0 : 1 << (j - 1);
      R e = (tail[j] / lead[j]);
      printf("n=%d Chat=%.15Lf err=%+.8Le k2=%+.8Le logV=%.10Lf\n", n,
             C * lead[j] / M[j], -e / (1 + e), sec[j] / lead[j],
             lgammal(n + 1) + logl(M[j] / C) - lgammal(3 + 2 * n));
    }
  }
  for (auto a : {0.125L, 0.75L, 1.25L})
    for (auto s : {2.L, 5.L})
      for (auto u : {0.L, 0.17L, 2.L, 24.L, 809.L}) {
        R avg = 0;
        int n = 512;
        for (int k = 0; k < n; k++) {
          R t = (k + .5L) * pi / (2 * n),
            x = a * a + (s * s - a * a) * sinl(t) * sinl(t);
          avg += (s * s - a * a) * cosl(t) * cosl(t) / (x + u * u) / n;
        }
        R q =
            (s * s - a * a) /
            ((u * u + a * a) * (1 + sqrtl((u * u + s * s) / (u * u + a * a))));
        assert(fabsl(avg / q - 1) < 1e-12L);
      }
  puts("all 30 Stieltjes profiles agree");
}
