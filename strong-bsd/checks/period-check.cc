#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <vector>
using namespace std;
using R = long double;
const R pi = acosl(-1.L);
vector<int> coefficients(int N, int b, int c, int e) {
  // y^2+y = x^3 + b x^2+c x+e
  vector<int> a(780), p(780);
  a[1] = 1;
  for (int n = 2; n < (int)a.size(); n++) {
    if (!p[n]) {
      for (int i = n; i < (int)a.size(); i += n)
        p[i] = n;
      vector<int> cnt(n);
      for (int i = 0; i < n; i++)
        cnt[i * (i + 1) % n]++;
      a[n] = n;
      for (int i = 0; i < n; i++)
        a[n] -= cnt[((((i + b) * i + c) * i + e) % n + n) % n];
    } else {
      int q = p[n];
      a[n] = a[q] * a[n / q] - (N % q && n / q % q == 0 ? q * a[n / q / q] : 0);
    }
  }
  return a;
}
R G(R x) {
  R q = expl(-2 * pi * x), total = 0;
  for (R v = q; v > 1e-36L; v *= q)
    total += log1pl(-v) - log1pl(v);
  return 24 * total;
}
R factorial(int r) { return tgammal(r + 1.L); }
R truncated(R x, int m, int r, long long d) {
  R u = expm1l(12 * x / d), z = 0;
  vector<R> c(r + 1);
  c[0] = 1;
  // derivative ((log(1+u))^r/r!)'=(log(1+u))^(r-1)/((r-1)!(1+u))
  R power = 1;
  for (int n = 1; n <= m; n++) {
    for (int j = r; j > 0; --j)
      c[j] = (c[j - 1] - (n - 1) * c[j]) / n;
    c[0] = 0;
    power *= u;
    z += power * c[r];
    if (n > r + 4 && fabsl(power) < 1e-76L)
      break;
  }
  return z * powl(d / 12.L, r);
}
void test(int N, int b, int c, int e, int r, int subdivisions) {
  auto a = coefficients(N, b, c, e);
  R h = 7.5L / subdivisions;
  cout << "N=" << N << " r=" << r << " steps=" << subdivisions << '\n';
  for (int l : {1, 2, 3, 4}) {
    int k = l * l * N, m = ceil(sqrtl(k));
    long long d = 12LL * N * k * m + 1;
    R ref = 0, approx = 0, diff = 0;
    for (int j = 0; j <= subdivisions; j++) {
      R t = h * j, y = expl(t) / sqrtl(N), q = expl(-2 * pi * y), v = q, f = 0;
      for (int n = 1; n < (int)a.size() && v > 1e-26L; n++, v *= q)
        f += a[n] * v;
      R x = t + (G(k * y) - G(k / (N * y))) / 12;
      R weight = 2 * pi * f * y *
                 (j == 0 || j == subdivisions ? 1
                  : j % 2                     ? 4
                                              : 2) *
                 h / 3;
      R exact = 2 * powl(t, r) / factorial(r);
      R value =
          truncated(x, m, r, d) + (r % 2 ? -1 : 1) * truncated(-x, m, r, d);
      ref += weight * exact;
      approx += weight * value;
      diff += weight * (value - exact);
    }
    cout << l * l << " " << setprecision(17) << ref << " " << approx << " "
         << setprecision(5) << diff << '\n';
  }
}
int main() {
  for (int n : {1024, 2048}) {
    test(37, 0, -1, 0, 1, n);
    test(389, 1, -2, 0, 2, n);
    test(5077, 0, -7, 6, 3, n);
  }
}
