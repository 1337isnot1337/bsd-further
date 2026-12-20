// Test E: y^2=x^3-x in degrees 1 and 2 using elementary finite-field
// arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
int p, nr;
int mod(int n) {
  n %= p;
  return n < 0 ? n + p : n;
}
int powp(int a, int n) {
  int r = 1;
  while (n) {
    if (n & 1)
      r = r * a % p;
    a = a * a % p;
    n /= 2;
  }
  return r;
}
struct K {
  int a = 0, b = 0;
  auto operator<=>(const K &) const = default;
};
K operator+(K u, K v) { return {mod(u.a + v.a), mod(u.b + v.b)}; }
K operator-(K u, K v) { return {mod(u.a - v.a), mod(u.b - v.b)}; }
K operator*(K u, K v) {
  return {mod(u.a * v.a + nr * u.b * v.b), mod(u.a * v.b + u.b * v.a)};
}
K conj(K u) { return {u.a, mod(-u.b)}; }
K operator/(K u, K v) {
  auto a = (v * conj(v)).a;
  assert(a);
  return u * conj(v) * K{powp(a, p - 2)};
}
struct Point {
  K x, y;
  bool inf = true;
  auto operator<=>(const Point &) const = default;
};
Point add(Point A, Point B) {
  if (A.inf)
    return B;
  if (B.inf)
    return A;
  if (A.x == B.x && A.y + B.y == K{})
    return {};
  auto m = A.x == B.x ? (K{3} * A.x * A.x - K{1}) / (K{2} * A.y)
                      : (A.y - B.y) / (A.x - B.x);
  K x = m * m - A.x - B.x;
  return {x, m * (A.x - x) - A.y, false};
}
Point mul(Point A, int n) {
  Point r;
  while (n) {
    if (n & 1)
      r = add(r, A);
    A = add(A, A);
    n /= 2;
  }
  return r;
}
int order(Point A, int h) {
  assert(mul(A, h).inf);
  int n = h;
  for (int d = 2; d * d <= n; ++d)
    if (n % d == 0) {
      while (n % d == 0)
        n /= d;
      while (h % d == 0 && mul(A, h / d).inf)
        h /= d;
    }
  if (n > 1 && mul(A, h / n).inf)
    h /= n;
  return h;
}
struct Mat {
  int a, b, c, d;
};
Mat operator*(Mat x, Mat y) {
  return {x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c,
          x.c * y.b + x.d * y.d};
}
pair<int, int> smith(Mat F) {
  F.a--;
  F.d--;
  int d = gcd(gcd(F.a, F.b), gcd(F.c, F.d));
  return {d, (F.a * F.d - F.b * F.c) / d};
}
int main() {
  int count = 0, pts = 0, largeImaginaryPart = 0, fails = 0;
  for (p = 3; p <= 139; p += 2) {
    bool prime = true;
    for (int i = 2; i * i <= p; i++)
      if (p % i == 0)
        prime = false;
    if (!prime)
      continue;
    nr = 2;
    while (powp(nr, (p - 1) / 2) == 1)
      ++nr;
    vector<vector<K>> sq(p * p);
    for (int i = 0; i < p * p; ++i) {
      K y{i % p, i / p}, q = y * y;
      sq[q.a + p * q.b].push_back(y);
    }
    vector<Point> group(1);
    int h = 1;
    for (int i = 0; i < p * p; ++i) {
      K x{i % p, i / p}, q = x * x * x - x;
      for (auto y : sq[q.a + p * q.b]) {
        group.push_back({x, y, false});
        if (!x.b && !y.b)
          h++;
      }
    }
    int a = p + 1 - h;
    Mat F;
    if (p % 4 == 1) {
      int v = lround(sqrt(p - a * a / 4));
      assert(a % 2 == 0 && a * a / 4 + v * v == p);
      F = {a / 2, -v, v, a / 2};
      if (v > 2)
        largeImaginaryPart++;
    } else {
      assert(a == 0);
      F = {1, -(p + 1) / 2, 2, -1};
    }
    int e1 = 1, e2 = 1;
    set<Point> image;
    for (auto Q : group) {
      if (!Q.x.b && !Q.y.b)
        e1 = lcm(e1, order(Q, h));
      e2 = lcm(e2, order(Q, group.size()));
      auto tr = add(Q, {conj(Q.x), conj(Q.y), Q.inf});
      assert(!tr.x.b && !tr.y.b);
      image.insert(tr);
    }
    assert((smith(F) == make_pair(h / e1, e1)));
    int h2 = group.size();
    assert((smith(F * F) == make_pair(h2 / e2, e2)));
    assert(int(image.size()) == h);
    Mat C = {0, -p, 1, a};
    fails += smith(C) != smith(F);
    if (p == 5 || p == 7 || p == 17 || p == 29)
      cout << p << " t=" << a << " base=" << h / e1 << "," << e1
           << " ext=" << h2 / e2 << "," << e2 << " trace=" << image.size()
           << "\n";
    count++;
    pts += h2;
  }
  cout << "primes " << count << " points " << pts << " split_imag_gt_2 "
       << largeImaginaryPart << " companion_mismatches " << fails << "\n";
}
