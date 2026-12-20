// Check absolute-value lifts on the curve y^2+y=x^3+x^2-2x (389a1).
// Build with g++ -std=c++20 -O2 rational-check.cc -lgmpxx -lgmp
#include <algorithm>
#include <array>
#include <cmath>
#include <gmpxx.h>
#include <iomanip>
#include <iostream>
#include <stdexcept>
using Rat = mpq_class;
using Int = mpz_class;
// Weierstrass coefficients for y^2+y=x^3+B x^2+C x+E.
static int curveB = 1, curveC = -2, curveE = 0;
struct Point {
  Rat x = 0, y = 0;
  bool origin = true;
};
Point neg(const Point &a) { return a.origin ? a : Point{a.x, -1 - a.y, false}; }
Point add(const Point &a, const Point &b) {
  if (a.origin)
    return b;
  if (b.origin)
    return a;
  Rat slope;
  if (a.x == b.x) {
    if (a.y != b.y || 2 * a.y + 1 == 0)
      return {};
    slope = (3 * a.x * a.x + 2 * curveB * a.x + curveC) / (2 * a.y + 1);
  } else
    slope = (a.y - b.y) / (a.x - b.x);
  Rat x = slope * slope - curveB - a.x - b.x;
  return {x, -1 - a.y - slope * (x - a.x), false};
}
Point multiple(int n, Point a) {
  Point v;
  for (; n; n >>= 1) {
    if (n & 1)
      v = add(v, a);
    if (n > 1)
      a = add(a, a);
  }
  return v;
}
Int denom(const Point &a) {
  if (a.origin)
    throw std::logic_error("section singular");
  Int d;
  mpz_sqrt(d.get_mpz_t(), a.x.get_den_mpz_t());
  if (d * d != a.x.get_den())
    throw std::logic_error("bad x denominator");
  return d;
}
long double logint(const Int &d) {
  long e;
  const auto v = mpz_get_d_2exp(&e, d.get_mpz_t());
  return std::log((long double)v) + e * std::log(2.L);
}
long residue(const Int &z, long q) { return mpz_fdiv_ui(z.get_mpz_t(), q); }
struct Entry {
  long num, den;
  long double logabs;
};
Entry evaluate(const Point &x, const Point &p, int k, int q) {
  const Point s = multiple(k, p), y = add(x, neg(s)), t = add(p, neg(s));
  Int u = denom(y) * denom(t), v = denom(add(y, p)) * denom(s);
  long a = residue(u, q), b = residue(v, q);
  if (!a || !b)
    throw std::logic_error("not a unit");
  return {a, b, logint(u) - logint(v)};
}
void equal_sign(long a, long b, long q) {
  if ((a - b) % q && (a + b) % q)
    throw std::logic_error("incompatible reductions");
}
bool prime(int q) {
  for (int k = 2; k * k <= q; ++k)
    if (q % k == 0)
      return false;
  return true;
}
int count(int q) {
  int n = 1;
  for (int x = 0; x < q; ++x)
    for (int y = 0; y < q; ++y)
      if ((y * (y + 1) - x * (x * x + curveB * x + curveC) - curveE) % q == 0)
        ++n;
  return n;
}
#ifndef BSD_CHECK_LIB
int main() {
  const std::array<Point, 2> p{{{0, 0, false}, {1, 0, false}}};
  const long double reg = 0.15246017794314376L;
  int passed = 0, total = 0;
  std::cout << "q h first sheared max_abs_error\n"
            << std::fixed << std::setprecision(9);
  for (int q : {17, 19, 23,  29,  31,  37,  41,  43,  47,  53,  59, 71,
                79, 97, 101, 127, 157, 191, 239, 283, 347, 419, 503}) {
    if (!prime(q) || q == 389)
      continue;
    bool good = true;
    for (auto &a : p)
      for (int k = 1; k <= 6; ++k)
        if (!residue(denom(multiple(k, a)), q))
          good = false;
    if (!good)
      continue;
    int h = count(q);
    auto x = multiple(h, p[0]), y = multiple(h, p[1]);
    std::array<Point, 3> pts{x, y, add(x, y)};
    for (auto &a : pts)
      if (residue(denom(a), q))
        throw std::logic_error("point did not reduce to origin");
    Entry m[2][3];
    for (int i = 0; i < 2; ++i) {
      for (int j = 0; j < 3; ++j) {
        const auto w = m[i][j] = evaluate(pts[j], p[i], 2, q);
        for (int k : {4, 6}) {
          const auto t = evaluate(pts[j], p[i], k, q);
          equal_sign(w.num * t.den, w.den * t.num, q);
          ++total;
        }
      }
      const auto &a = m[i][0], &b = m[i][1], &c = m[i][2];
      equal_sign(a.num * b.num * c.den, a.den * b.den * c.num, q);
      ++total;
    }
    auto det = [&](int k) {
      return (m[0][0].logabs * m[1][k].logabs -
              m[0][k].logabs * m[1][0].logabs) /
             (h * h);
    };
    auto r1 = det(1), r2 = det(2);
    std::cout << q << ' ' << h << ' ' << r1 << ' ' << r2 << ' '
              << std::max(std::abs(r1 - reg), std::abs(r2 - reg)) << std::endl;
    ++passed;
  }
  std::cout << "primes " << passed << " checks " << total << " reference "
            << reg << std::endl;
  return passed == 0;
}
#endif
