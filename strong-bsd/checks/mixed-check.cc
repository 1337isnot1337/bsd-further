// Additional checks at conductor 389. See the reproduction command in
// mixed-tests.md.
#define BSD_MOMENT_LIB
#include "moment-check.cc"

// Work in a cyclic basis of the first augmentation quotient.
struct Place {
  int p, h;
  vector<int> e;
  int row[2][2];
  Place(int p, const vector<Point> &P) : p(p), h(::count(p)), e(p) {
    for (int t = 2; t < p; ++t) {
      int n = 0, x = 1;
      do {
        e[x] = n++;
        x = x * t % p;
      } while (x != 1);
      if (n == p - 1)
        break;
      if (t == p - 1)
        throw logic_error("no generator");
    }
    for (int j = 0; j < 2; ++j) {
      auto X = multiple(h, P[j]);
      if (residue(denom(X), p))
        throw logic_error("not a relation");
      for (int i = 0; i < 2; ++i) {
        row[i][j] = -1;
        for (int b : {2, 4, 6}) {
          if (!residue(denom(multiple(b, P[i])), p) ||
              !residue(denom(multiple(b - 1, P[i])), p))
            continue;
          auto w = evaluate(X, P[i], b, p);
          row[i][j] = (e[w.num] - e[w.den] + p - 1) % (p - 1);
          break;
        }
        if (row[i][j] < 0)
          throw logic_error("no section");
      }
    }
  }
};

int exact(const Paths &S, int a, int m) {
  R x = 2 * S(a, m);
  if (x != roundl(x))
    throw logic_error("non-integral");
  return int(x);
}

int main() {
  Curve E{389, 1, -2, 0, 2, 4.98042512171011L};
  auto coeff = traces(E);
  Paths S(E, coeff);
  certify(S, coeff);
  int nmod = 0, fixed = 0, nonzero = 0;
  long nsym = 0;
  for (int m = 3; m <= 2000; ++m) {
    if (m % 389 == 0)
      continue;
    ++nmod;
    vector<int> inv(m), k(m), lift(m);
    int sum = 0, half = 0;
    for (int a = 1; a < m; ++a)
      if (gcd(a, m) == 1) {
        ++nsym;
        k[a] = exact(S, a, m);
        Int r = 389 * a, modulus = m;
        if (!mpz_invert(r.get_mpz_t(), r.get_mpz_t(), modulus.get_mpz_t()))
          throw logic_error("unit expected");
        inv[a] = int(r.get_si());
        sum += k[a];
      }
    for (int a = 1; a < m; ++a)
      if (gcd(a, m) == 1) {
        int b = inv[m - a];
        if (!b || (389L * a * b + 1) % m || k[b] != k[a] || k[m - a] != k[a])
          throw logic_error("symmetry");
        if (a == b) {
          ++fixed;
          nonzero += k[a] != 0;
          if (k[a] % 2)
            throw logic_error("odd fixed coefficient");
        }
        lift[a] = a < b ? k[a] : a == b ? k[a] / 2 : 0;
        half += lift[a];
      }
    if (sum || half)
      throw logic_error("augmentation");
    for (int a = 1; a < m; ++a)
      if (k[a] != lift[a] + lift[inv[m - a]])
        throw logic_error("full lift");
  }
  cout << "moduli " << nmod << " symbols " << nsym << " fixed " << fixed
       << " nonzero-fixed " << nonzero << endl;
  vector<Place> places;
  for (int p = 7; p <= 151; ++p)
    if (prime(p))
      places.emplace_back(p, vector<Point>{{0, 0, false}, {1, 0, false}});
  int pos = 0, neg = 0, amb = 0, zero = 0, bad = 0;
  long size = 0;
  for (auto &x : places)
    for (auto &y : places)
      if (x.p < y.p) {
        int m = x.p * y.p, d = gcd(x.p - 1, y.p - 1);
        long val = 0;
        for (int a = 1; a < m; ++a)
          if (a % x.p && a % y.p) {
            val += long(exact(S, a, m)) * x.e[a % x.p] * y.e[a % y.p];
            ++size;
          }
        auto pair = [](const Place &u, const Place &v) {
          return u.row[0][0] * v.row[1][1] - u.row[0][1] * v.row[1][0];
        };
        int r = 2 * (pair(x, y) + pair(y, x));
        int b = (val % d + d) % d, c = (r % d + d) % d;
        cout << x.p << " " << y.p << " " << d << " " << b << " " << c << "\n";
        if (!b && !c)
          ++zero;
        else if (b == c && (b + c) % d == 0)
          ++amb;
        else if (b == c)
          ++pos;
        else if ((b + c) % d == 0)
          ++neg;
        else
          ++bad;
      }
  cout << "symbols " << size << " positive " << pos << " negative " << neg
       << " ambiguous " << amb << " zero " << zero << " bad " << bad << endl;
  return bad || neg ? 1 : 0;
}
