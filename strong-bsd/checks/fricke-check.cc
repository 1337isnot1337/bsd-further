// Manin paths and the sharp Mellin test at ranks two and three.
// Build with g++ -O3 -std=c++20 fricke-check.cc
#include <cmath>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using R = long double;
const R pi = acosl(-1.L);
struct Curve {
  int N, b, c, e, r;
  R omega;
};
// Coefficients for y^2+y=x^3+b x^2+c x+e at prime conductor N.
vector<int> traces(Curve E) {
  int lim = 7 * E.N;
  vector<int> a(lim + 1), spf(lim + 1);
  a[1] = 1;
  for (int n = 2; n <= lim; ++n) {
    if (!spf[n]) {
      for (int k = n; k <= lim; k += n)
        if (!spf[k])
          spf[k] = n;
      vector<int> freq(n);
      for (long i = 0; i < n; ++i)
        ++freq[(i * (i + 1)) % n];
      a[n] = n;
      for (long i = 0; i < n; ++i)
        a[n] -= freq[(((i + E.b) * i * i + E.c * i + E.e) % n + n) % n];
    } else {
      int p = spf[n], u = n / p;
      a[n] = a[p] * a[u] - (u % p == 0 && p != E.N ? p * a[u / p] : 0);
    }
  }
  return a;
}
vector<int> inverses(int p) {
  vector<int> out(p);
  out[1] = 1;
  for (int n = 2; n < p; ++n)
    out[n] = p - (long(p / n) * out[p % n]) % p;
  return out;
}
struct Paths {
  Curve e;
  vector<int> inv;
  vector<R> values;
  Paths(Curve E, const vector<int> &a) : e(E), inv(inverses(E.N)), values(E.N) {
    int N = E.N;
    vector<R> agg(N), costab(N), F(N);
    for (int k = 0; k < N; ++k)
      costab[k] = cosl(2 * pi * k / N);
    for (int k = 1; k < (int)a.size(); ++k)
      agg[k % N] += R(a[k]) * expl(-2 * pi * k / N) / k;
    for (int i = 0; i < N; ++i)
      for (int k = 0; k < N; ++k)
        F[i] += agg[k] * costab[(i * k) % N];
    // Real part of the symbol from infinity to t/N, divided by the period.
    for (int t = 1; t < N; ++t)
      values[t] = (F[t] - F[inv[t]]) / e.omega;
  }
  R operator()(int a, int q) const {
    int u = 1, v = 0, sign = -1;
    R sum = 0;
    while (q) {
      int w = (a / q) * v + u;
      if (w % e.N) {
        int t = ((long)sign * v * inv[w % e.N] % e.N + e.N) % e.N;
        sum += (e.r % 2 ? -1 : 1) * values[t];
      }
      u = v;
      v = w;
      sign = -sign;
      a %= q;
      swap(a, q);
    }
    return sum;
  }
};
R reference(Curve E, const vector<int> &a) {
  R sum = 0;
  const int subdivisions = 2048;
  const R h = 8.L / subdivisions;
  for (int i = 0; i <= subdivisions; ++i) {
    R t = i * h, y = expl(t) / sqrtl(E.N), u = expl(-2 * pi * y), v = u, f = 0;
    for (int n = 1; n < (int)a.size() && v > 1e-24L; v *= u, ++n)
      f += a[n] * v;
    sum += (i == 0 || i == subdivisions ? 1
            : i % 2                     ? 4
                                        : 2) *
           y * f * powl(t, E.r);
  }
  return 4 * pi * sum * h / (3 * tgammal(E.r + 1) * E.omega);
}
// Euler-Maclaurin primitive for (log(C t))^d/t^j, d=1 or 2.
// Its value at b minus its value at a approximates the sum on [a,b).
R endpoint(R t, R C, int d, int j) {
  const R beta[5] = {1.L / 12, -1.L / 720, 1.L / 30240, -1.L / 1209600,
                     1.L / 47900160};
  R l = logl(C * t), value = d == 1 ? l : l * l, v = 1;
  for (int i = 0; i < j; ++i)
    v /= t;
  R I = 0;
  if (j == 1)
    I = l * value / (d + 1);
  else {
    R u = 1.L / (1 - j);
    I = t * v * u *
        (value - u * (d == 1 ? 1 : 2 * l) + (d == 1 ? 0 : 2 * u * u));
  }
  R ans = I - v * value / 2;
  R a = 0, b = d == 1, c = d == 2;
  for (int i = 0; i < 9; ++i) {
    a = b - (j + i) * a;
    b = 2 * c - (j + i) * b;
    c *= -(j + i);
    v /= t;
    if (i % 2 == 0)
      ans += beta[i / 2] * v * (a + l * (b + l * c));
  }
  return ans;
}
pair<R, R> fast(const vector<R> &s, Curve E, int q, int K) {
  const R C = sqrtl(E.N);
  const int d = E.r - 1, m = int(q / C);
  const R D = R(q) * (q + 1) / (R(q) * m + 1), factor = tgammal(d + 1);
  const R H = factor * q * q * q * q, alpha = (2 * R(q) * q * q - 1) / (H * q),
          c0 = log1pl(1 / H);
  R sharp = 0, lift = 0;
  for (int a = 1; a < q; ++a) {
    if (fabsl(s[a]) < 1e-15L)
      continue;
    R x = R(a) / q, lo = K + x, hi = q + x + (a <= m);
    R g = endpoint(hi, C, d, 1) - endpoint(lo, C, d, 1), u = 0;
    R p = 1;
    for (int j = 0; j <= (q > 10000 ? 2 : 4); ++j) {
      u += (j ? p / j : c0) * (endpoint(hi, D, d, j) - endpoint(lo, D, d, j));
      p *= alpha;
    }
    for (int i = int(a <= m); i < K; ++i) {
      R t = i + x, l = logl(C * t), z = logl(D * t);
      g += (d == 1 ? l : l * l) / t;
      u += (d == 1 ? z : z * z) * (c0 - log1pl(-alpha / t));
    }
    sharp += s[a] * g;
    lift += s[a] * u;
  }
  return {2 * sharp / (factor * q), q * lift};
}
void run(Curve E) {
  auto a = traces(E);
  Paths path(E, a);
  const R ref = reference(E, a);
  cout << "N " << E.N << " rank " << E.r << " reference " << setprecision(13)
       << ref << '\n';
  cout << "q sharp lifted reference_delta lift_delta\n";
  for (int q : {101, 251, 503, 1009, 2003, 4001, 10007, 100003, 1000003}) {
    vector<R> s(q);
    R check = 0;
    for (int j = 1; j < q; ++j) {
      s[j] = path(j, q);
      check += s[j];
    }
    if (fabsl(check) > 1e-9L)
      throw logic_error("Hecke sum failed");
    for (int j = 1; j < q; ++j)
      if (fabsl(s[j] - s[q - j]) > 1e-10L)
        throw logic_error("parity failed");
    const int d = E.r - 1, m = int(q / sqrtl(E.N));
    R fact = tgammal(d + 1), sharp = 0, lift = 0;
    R H = fact * q * q * q * q, lambda = 2 * R(q) * q * q - 1;
    auto [sFast, lFast] = fast(s, E, q, 20);
    if (q > 1009) {
      sharp = sFast;
      lift = lFast;
    } else {
      for (int n = m + 1; n <= m + q * q; ++n) {
        if (n % q == 0)
          continue;
        R x = logl(n * sqrtl(E.N) / q),
          y = logl((q + 1.L) * n / (q * R(m) + 1));
        R z = log1pl(1 / H) - log1pl(-lambda / (H * n));
        sharp += 2 * s[n % q] * (d == 1 ? x : x * x) / (fact * n);
        lift += q * s[n % q] * z * (d == 1 ? y : y * y);
      }
      if (fabsl(sFast - sharp) > 1e-11L || fabsl(lFast - lift) > 1e-11L)
        throw logic_error("acceleration mismatch");
    }
    cout << q << ' ' << sharp << ' ' << lift << ' ' << sharp - ref << ' '
         << lift - sharp << endl;
  }
}
#ifndef BSD_CHECK_LIB
int main() {
  run({389, 1, -2, 0, 2, 4.98042512171011L});
  run({5077, 0, -7, 6, 3, 4.151687983086933L});
}
#endif
