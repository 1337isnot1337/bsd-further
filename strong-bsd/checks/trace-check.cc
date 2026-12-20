// Build with g++ -std=c++20 -O2 trace-check.cc -lmpfr -lgmp
// Check normalized traces of log absolute values, not branches of complex
// logarithms.
#include <boost/multiprecision/mpfr.hpp>
#include <iomanip>
#include <iostream>
#include <stdexcept>
using namespace boost::multiprecision;
using R = mpfr_float_100;
const R pi = acos(R(-1));
struct Point {
  R x, y;
  Point scale(R a) const { return {x * a, y * a}; }
  Point upper(long long n) const { return {x + n, y}; }
  Point invert() const {
    R d = x * x + y * y;
    return {-x / d, y / d};
  }
  Point lower(long long n) const { return invert().upper(-n).invert(); }
};
R log_factor(R u, R phase) {
  R t = exp(-2 * pi * u);
  return log(1 - 2 * t * cos(2 * pi * phase) + t * t) / 2;
}
R delta(Point z) {
  // log|Delta(z)|+6log Im z is invariant.
  R y0 = z.y;
  while (true) {
    z.x -= floor(z.x + R("0.5"));
    if (z.x * z.x + z.y * z.y >= 1)
      break;
    z = z.invert();
  }
  R v = 6 * log(z.y / y0) - 2 * pi * z.y;
  for (int n = 1; n * z.y < 31; ++n)
    v += 24 * log_factor(n * z.y, n * z.x);
  return v;
}
R siegel5(Point z, int a) {
  int b = 0;
  while (true) {
    R n = floor(z.x + R("0.5"));
    z.x -= n;
    b = (b + a * fmod(n, R(5)).convert_to<int>()) % 5;
    if (z.x * z.x + z.y * z.y >= 1)
      break;
    z = z.invert();
    int old = a;
    a = b;
    b = -old;
  }
  R u = R((a + 5) % 5) / 5, v = R(b) / 5;
  R val = -pi * z.y * (u * u - u + R(1) / 6);
  for (int n = 0; n * z.y < 31; ++n) {
    val += log_factor((n + u) * z.y, (n + u) * z.x + v);
    val += log_factor((n + 1 - u) * z.y, (n + 1 - u) * z.x - v);
  }
  return val;
}
R logZ(Point z) { return siegel5(z.scale(5), 1) - siegel5(z.scale(5), 2); }
constexpr int N = 389;
R D(Point z, long long k) {
  return 12 * log(k / sqrt(R(N))) + delta(z.scale(k)) -
         delta(z.scale(R(N) / k));
}
R S(Point z, int p, long long k, int aux) {
  return aux * (p * D(z, k) - D(z, k / p)) - p * D(z, aux * k) +
         D(z, aux * k / p);
}
template <class Function> R trace(Point z, int p, long long L, Function fun) {
  long long M = L / N;
  R sum = 0;
  int count = 0;
  auto add = [&](Point w) {
    sum += fun(w);
    count++;
  };
  for (int u = 0; u < p; u++)
    for (int v = 0; v < p; v++)
      add(z.upper(M * v).lower(L * u));
  if (M % p != 0) {
    int i = 1;
    while ((M * L * i + 1) % p != 0) {
      if (++i >= p)
        throw std::runtime_error("bad level");
    }
    for (int v = 0; v < p; v++)
      add(z.upper(M * v).lower(L * i).upper(M));
  }
  return sum / count;
}
int main() {
  Point z = {R(5) / 17, R(3) / 19};
  R maxerr = 0;
  auto test = [&](const char *label, int p, R got, R target) {
    R error = abs(got - target) / (1 + abs(target));
    std::cout << label << " p=" << p << " scaled error " << std::scientific
              << std::setprecision(3) << error << "\n";
    if (error > maxerr)
      maxerr = error;
  };
  constexpr int a = 5;
  for (int p : {2, 3, 7}) {
    R level0 = (p - 1) * (a * D(z, N) - D(z, a * N));
    test("first", p,
         trace(z, p, a * N, [&](Point w) { return S(w, p, N * p, a); }),
         level0);
    test("next", p,
         trace(z, p, a * N * p, [&](Point w) { return S(w, p, N * p * p, a); }),
         S(z, p, N * p, a));
  }
  int p = 11;
  auto U = [](Point w) -> R { return logZ(w.scale(N)) - N * logZ(w); };
  auto extra = [&](Point w) -> R { return p * U(w.scale(p)) - U(w); };
  test("twisted first", p, trace(z, p, a * N, extra), (p - 1) * U(z));
  test("twisted next", p,
       trace(z, p, a * N * p, [&](Point w) { return extra(w.scale(p)); }),
       extra(z));
  R direct = -2 * pi * z.y / 5;
  for (int n = 1; n * z.y < 31; ++n)
    if (n % 5)
      direct +=
          (n % 5 == 1 || n % 5 == 4 ? 1 : -1) * log_factor(n * z.y, n * z.x);
  test("Siegel product", p, logZ(z), direct);
  return maxerr < R("1e-57") ? 0 : 1;
}
