// Split degree-two divisors on y^2=x^3-x.  Compile with C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
using namespace std;
using U = uint64_t;
constexpr array<unsigned, 7> steps = {10, 20, 40, 60, 80, 100, 120};
constexpr array<unsigned, 4> places = {2, 3, 5, 7};

// Weight of the box max(|a|,|b|)<=B^(2/3) in its real and p-adic main term.
// Quadrature is diagnostic only. Local depths beyond 48 have negligible mass.
double boxFraction(int j, double t, double omega, const array<int, 4> &n) {
  if (j < 0) {
    if (t <= 1.6)
      return 2 * t / omega;
    int M = 32768;
    double sum = 0, h = acos(-1.) / (2 * M);
    for (int i = 0; i < M; i++) {
      double x = (i + .5) * h;
      sum += min(t * sin(x) * cos(x), 1 / sqrt(1 + sin(x) * sin(x)));
    }
    return 4 * h * sum / omega;
  }
  int p = places[j];
  double result = 0, z = 0, power = 1;
  for (int k = 0; k <= 48; k++) {
    double weight = j ? (k ? 2. * (p - 1) * (p - 1) / (p * p * power)
                           : double((p - 1) * (n[j] - 4)) / (2 * p * p))
                      : (k ? (k == 1 ? 1 : 3) / (8 * power) : 0);
    if (weight > 0)
      result += weight * boxFraction(j - 1, t / power, omega, n);
    z += weight;
    power *= p;
  }
  return result / z;
}

int main() {
  array<array<U, places.size()>, steps.size()> hits{};
  constexpr U top = steps.back() * steps.back();
  static_assert(top <= 20000);
  // F=4ab(a-b)(a+b); on both real split intervals use the rotation x -> -1/x.
  for (U a = 2; a <= top; a++)
    for (U b = 1; b < a; b++) {
      if (((a | b) & 1) == 0)
        continue;
      U x = a * b * (a - b) * (a + b);
      int twos = countr_zero(x);
      if (twos % 2)
        continue;
      U rest = x >> twos;
      if (rest % 8 != 1 || gcd(a, b) != 1)
        continue;
      // Remove any rationally split fiber, independently of the rank of E.
      U root = llround(sqrt(double(rest)));
      if (root * root == rest)
        continue;
      for (size_t j = 0; j < places.size(); j++) {
        if (j) {
          U p = places[j], u = x;
          int power = 0;
          while (u % p == 0) {
            power++;
            u /= p;
            rest /= p;
          }
          if (power % 2)
            break;
          bool square = false;
          for (U i = 1; i <= p / 2; i++)
            square |= (i * i % p == u % p);
          if (!square)
            break;
        }
        for (size_t k = 0; k < steps.size(); k++) {
          U r = steps[k] * steps[k];
          if (a <= r && rest <= r * r * r)
            hits[k][j] += 2;
        }
      }
    }
  const double pi = acos(-1.), omega = tgamma(.25) * tgamma(.5) / tgamma(.75);
  array<int, 4> groupSize{};
  double coeff = omega * 2 / (4 * pi * pi / 6);
  cout << setprecision(9) << "omega " << omega << '\n';
  for (size_t j = 0; j < places.size(); j++) {
    int p = places[j], n = p;
    if (j) {
      n = 1;
      for (int x = 0; x < p; x++)
        for (int y = 0; y < p; y++)
          n += ((y * y - x * x * x + x) % p == 0);
      coeff *= double(n) / p;
    }
    groupSize[j] = n;
    coeff *= double(p) / (2 * (p + 1));
    cout << "through " << p << "  n_p " << n << "  predicted " << coeff << "\n";
    for (size_t k = 0; k < steps.size(); k++) {
      U s = steps[k], B = s * s * s;
      cout << "B " << B << " N " << hits[k][j] << " N/B "
           << double(hits[k][j]) / B << " ratio " << hits[k][j] / (B * coeff)
           << " finiteBoxPred "
           << B * coeff * boxFraction(j, s, omega, groupSize)
           << " actual/finiteBoxPred "
           << hits[k][j] / (B * coeff * boxFraction(j, s, omega, groupSize))
           << '\n';
    }
  }
}
