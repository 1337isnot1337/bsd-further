#include <cassert>
#include <cmath>
#include <cstdio>
#include <vector>
using Real = long double;
int main() {
  constexpr int M = 16384;
  std::vector<Real> v(M);
  for (int i = 0; i < M; i++) {
    Real t = (i + 1) / logl(3 + i);
    v[i] = 1 / (t * t);
  }
  for (int n : {8, 32, 128, 512}) {
    Real lo = 0, hi = 1e8;
    for (int j = 0; j < 66; j++) {
      Real x = (lo + hi) / 2, avg = 0;
      for (auto z : v)
        avg += x * z / (1 + x * z);
      if (avg < n)
        lo = x;
      else
        hi = x;
    }
    Real s2 = (lo + hi) / 2;
    auto eval = [&](int mode) {
      std::vector<Real> c(n + 1, 0);
      c[0] = 1;
      Real ld = 0;
      for (int i = 0; i < M; i += 2) {
        Real k = mode == 0 ? 0 : (mode == 1 ? 1 : 1 / sqrtl(1 + i / 2)) * .6L;
        if ((mode == 1 || mode == 3) && i > 0)
          k = 0;
        if (mode == 3 && i == 0)
          k = 1;
        Real a = v[i] * s2, b = v[i + 1] * s2, t = a + b,
             d = a * b * (1 - k * k);
        Real z = 1 + t + d;
        ld += log1pl(-k * k * (a / (1 + a)) * (b / (1 + b)));
        for (int j = std::min(i + 2, n); j >= 0; j--)
          c[j] =
              (c[j] + (j > 0 ? t * c[j - 1] : 0) + (j > 1 ? d * c[j - 2] : 0)) /
              z;
      }
      return c[n] * expl(ld);
    };
    Real f = eval(0);
    printf("n=%d finite=%.10Lf slow=%.10Lf singular=%.10Lf\n", n, eval(1) / f,
           eval(2) / f, eval(3) / f);
  }
}
