// Check the full integral augmentation quotient and small order-l moments.
// Build with g++ -O3 -std=c++20 moment-check.cc -lflint -lgmpxx -lgmp
#define BSD_CHECK_LIB
#include "fricke-check.cc"
#include "rational-check.cc"
#include <flint/arb.h>
#include <numeric>
// Isolate the three simple real roots, all between -8 and 8 on these models.
void period(arb_t omega, Curve E, int prec) {
  arb_ptr roots = _arb_vec_init(3);
  int nr = 0;
  const long D = 1L << 30;
  auto sgn = [&](long k) {
    __int128 x = k, t = D;
    auto y = 4 * x * x * x + 4 * E.b * x * x * t + 4 * E.c * x * t * t +
             (4 * E.e + 1) * t * t * t;
    if (y == 0)
      throw logic_error("dyadic root");
    return y > 0;
  };
  for (long k = -8 * D; k < 8 * D; k += D / 8) {
    long lo = k, hi = k + D / 8;
    if (sgn(lo) == sgn(hi))
      continue;
    if (nr == 3)
      throw logic_error("root count");
    while (hi - lo > 1) {
      long mid = lo + (hi - lo) / 2;
      if (sgn(lo) == sgn(mid))
        lo = mid;
      else
        hi = mid;
    }
    arb_set_si(roots + nr, lo);
    arb_add_error_2exp_si(roots + nr, 0);
    arb_mul_2exp_si(roots + nr, roots + nr, -30);
    ++nr;
  }
  if (nr != 3)
    throw logic_error("not three roots");
  for (int j = 0; j < 2; ++j) {
    arb_sub(roots + j, roots + 2, roots + j, prec);
    arb_sqrt(roots + j, roots + j, prec);
  }
  arb_agm(roots + 2, roots, roots + 1, prec);
  arb_const_pi(omega, prec);
  arb_mul_2exp_si(omega, omega, 1);
  arb_div(omega, omega, roots + 2, prec);
  _arb_vec_clear(roots, 3);
}
void certify(Paths &S, const vector<int> &a) {
  const int N = S.e.N, prec = 96;
  if (!prime(N) || a[N] != (S.e.r % 2 ? -1 : 1))
    throw logic_error("conductor/sign mismatch");
  for (int ell : {2, 3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163}) {
    bool witness = false;
    for (int p : {2, 3, 5, 11}) {
      if (p == ell)
        continue;
      bool root = false;
      for (int i = 0; i < ell; ++i)
        if ((i * i - a[p] * i + p) % ell == 0)
          root = true;
      if (!root)
        witness = true;
    }
    if (!witness)
      throw logic_error("isogeny check failed");
  }
  arb_ptr u = _arb_vec_init(5 * N), f = u + N, table = f + N, perm = table + N,
          tmp = perm + N;
  arb_t omega, pi, t;
  arb_init(omega);
  arb_init(pi);
  arb_init(t);
  period(omega, S.e, prec);
  arb_const_pi(pi, prec);
  for (int i = 0; i < N; ++i) {
    arb_mul_ui(t, pi, 2 * i, prec);
    arb_div_ui(t, t, N, prec);
    arb_cos(table + i, t, prec);
  }
  for (int k = 1; k <= 7 * N; ++k) {
    arb_mul_si(t, pi, -2 * k, prec);
    arb_div_ui(t, t, N, prec);
    arb_exp(t, t, prec);
    arb_mul_si(t, t, a[k], prec);
    arb_div_ui(t, t, k, prec);
    arb_add(u + k % N, u + k % N, t, prec);
  }
  for (int i = 1; i < N; ++i) {
    for (int k = 0; k < N; ++k)
      arb_set(perm + k, table + (i * k) % N);
    arb_dot(f + i, nullptr, 0, u, 1, perm, 1, N, prec);
    arb_add_error_2exp_si(f + i, -45);
  }
  fmpz_t integer;
  fmpz_init(integer);
  // From F(0)=(1+a_N)F(i/sqrt(N)), with 4F(0)/omega integral.
  if (a[N] == 1) {
    arb_sqrt_ui(tmp + 1, N, prec);
    arb_zero(tmp);
    for (int k = 1; k <= 7 * N; ++k) {
      arb_mul_si(t, pi, -2 * k, prec);
      arb_div(t, t, tmp + 1, prec);
      arb_exp(t, t, prec);
      arb_mul_si(t, t, a[k], prec);
      arb_div_ui(t, t, k, prec);
      arb_add(tmp, tmp, t, prec);
    }
    arb_add_error_2exp_si(tmp, -45);
    arb_mul_2exp_si(tmp, tmp, 3);
    arb_div(tmp, tmp, omega, prec);
    if (!arb_get_unique_fmpz(integer, tmp) || !fmpz_is_zero(integer))
      throw logic_error("cannot certify central vanishing");
  }
  for (int i = 1; i < N; ++i) {
    arb_sub(tmp, f + i, f + S.inv[i], prec);
    arb_mul_2exp_si(tmp, tmp, 2);
    arb_div(tmp, tmp, omega, prec);
    if (!arb_get_unique_fmpz(integer, tmp) || !fmpz_fits_si(integer))
      throw logic_error("no unique integer in interval");
    long z = fmpz_get_si(integer);
    if (z % 2 != 0 || abs(z) > 1000 || fabsl(z - 4 * S.values[i]) > 1e-9L)
      throw logic_error("quarter period mismatch");
    S.values[i] = z / 4.L;
  }
  cout << "certified N=" << N << " edges=" << N - 1 << endl;
  fmpz_clear(integer);
  arb_clear(t);
  arb_clear(omega);
  arb_clear(pi);
  _arb_vec_clear(u, 5 * N);
}

struct Quotient {
  int q, l;
  vector<int> projection, top;
  Quotient(int q, int l, int r) : q(q), l(l), projection(q), top(q) {
    int t = 0;
    for (int a = 1; a < q; ++a) {
      int y = 1;
      for (int j = 0; j < (q - 1) / l; ++j)
        y = y * a % q;
      projection[a] = y;
      if (y != 1)
        t = y;
    }
    if (!t)
      throw logic_error("trivial quotient");
    top[1] = 1;
    for (int j = 0; j < l - 1 - r; ++j) {
      auto p = top;
      for (int x = 1; x < q; ++x)
        top[x] = (p[x * t % q] - p[x] + l) % l;
    }
  }
  // Extract the identity coefficient after multiplying up to augmentation
  // degree l-1.
  int value(const vector<int> &f, int n, int x = 1) const {
    if (!n)
      return top[x];
    return (l + value(f, n - 1, x * projection[f[n - 1]] % q) -
            value(f, n - 1, x)) %
           l;
  }
};
// Test exact membership in powers of the augmentation ideal of Z[C].
// Each integration constant is fixed by the vanishing sum at the next step.
using Coeff = __int128;
bool member(vector<Coeff> a, int k) {
  const int q = a.size();
  int t = 2;
  for (; t < q; ++t) {
    int x = t, b = 1;
    while (x != 1) {
      x = x * t % q;
      ++b;
    }
    if (b == q - 1)
      break;
  }
  if (t == q)
    throw logic_error("expected cyclic group");
  for (int j = 0; j < k; ++j) {
    if (accumulate(a.begin() + 1, a.end(), Coeff(0)) != 0)
      return false;
    if (j + 1 == k)
      return true;
    vector<Coeff> b(q);
    for (int x = 1, y = t; y != 1; x = y, y = y * t % q)
      b[y] = b[x] + a[x];
    auto z = accumulate(b.begin() + 1, b.end(), Coeff(0));
    if (z % (q - 1))
      return false;
    for (int i = 1; i < q; ++i)
      a[i] = b[i] - z / (q - 1);
  }
  return true;
}
// A finite table of denominators of fixed rational points on each test model.
using Column = array<int, 3>;
struct Denominator {
  Column v;
  Int d;
};
Point combination(const Column &v, const vector<Point> &p) {
  Point x;
  for (size_t i = 0; i < p.size(); ++i) {
    Point z = multiple(abs(v[i]), p[i]);
    x = add(x, v[i] < 0 ? neg(z) : z);
  }
  return x;
}
vector<Denominator> table(const vector<Point> &p) {
  int r = p.size();
  vector<Denominator> ans;
  if (r == 1)
    return ans;
  int bound = r == 2 ? 42 : 14;
  for (int i = 0; i <= bound; ++i)
    for (int j = i ? -bound : 0; j <= bound; ++j)
      for (int k = r == 2 ? 0 : (i || j ? -bound : 1);
           k <= (r == 2 ? 0 : bound); ++k) {
        if (!i && !j && !k)
          continue;
        Column v{i, j, k};
        ans.push_back({v, denom(combination(v, p))});
      }
  auto norm = [](Column v) {
    return inner_product(v.begin(), v.end(), v.begin(), 0);
  };
  stable_sort(ans.begin(), ans.end(), [&](const auto &x, const auto &y) {
    return norm(x.v) < norm(y.v);
  });
  return ans;
}
int witness(const vector<Denominator> &points, int q, int h, int r,
            vector<Column> &out) {
  if (r == 1) {
    out = {{h, 0, 0}};
    return h;
  }
  vector<Column> a;
  for (auto &it : points) {
    if (residue(it.d, q))
      continue;
    Column x = it.v;
    for (size_t i = 0; i < a.size(); ++i) {
      Column y = a[i];
      for (size_t j = 0; j < (r == 3 ? i : 1); ++j) {
        Column z = r == 3 ? a[j] : Column{0, 0, 1};
        int d = x[0] * (y[1] * z[2] - y[2] * z[1]) +
                x[1] * (y[2] * z[0] - y[0] * z[2]) +
                x[2] * (y[0] * z[1] - y[1] * z[0]);
        if (d && h % abs(d) == 0) {
          out = {x, y};
          if (r == 3)
            out.push_back(z);
          if (d < 0)
            swap(out[0], out[1]);
          return abs(d);
        }
      }
    }
    a.push_back(x);
  }
  throw logic_error("no witness N test at q=" + to_string(q));
}

void groupcheck(const Curve &E, int q, int h, const vector<int> &sym,
                const vector<vector<int>> &u, int index) {
  int r = E.r;
  vector<Coeff> a(sym.begin(), sym.end()), b(q);
  bool lower = member(a, r);

  vector<int> p(r);
  iota(p.begin(), p.end(), 0);
  do {
    int sign = r % 2 ? 2 : -2;
    vector<Coeff> v(q);
    v[1] = 1;
    for (int i = 0; i < r; ++i) {
      for (int j = 0; j < i; ++j)
        if (p[j] > p[i])
          sign = -sign;
      auto old = v;
      for (int x = 1; x < q; ++x)
        v[x] = -old[x];
      for (int x = 1; x < q; ++x)
        v[x * u[i][p[i]] % q] += old[x];
    }
    for (int x = 1; x < q; ++x)
      b[x] += index * sign * v[x];
  } while (next_permutation(p.begin(), p.end()));
  for (int x = 1; x < q; ++x)
    a[x] -= b[x];
  bool eq = member(a, r + 1), nz = !member(b, r + 1);
  if (!lower || !eq)
    throw logic_error("integral group-ring comparison failed");
  int order = 1;
  for (; order < q; ++order) {
    if ((q - 1) % order)
      continue;
    auto v = b;
    for (auto &x : v)
      x *= order;
    if (member(v, r + 1))
      break;
  }
  if (order == q || (order != 1) != nz)
    throw logic_error("unexpected order");
  cout << "integral " << E.N << " " << q << " " << h << " " << lower << " "
       << eq << " " << nz << " " << index << " " << order << '\n';
}
void compare(Curve E, vector<Point> p, int cutoff) {
  curveB = E.b;
  curveC = E.c;
  curveE = E.e;
  auto a = traces(E);
  Paths S(E, a);
  certify(S, a);
  int r = E.r, positive = 0, negative = 0, zero = 0, unknown = 0;
  const auto points = table(p);
  R rounding = 0;
  for (int q = 7; q <= cutoff; ++q) {
    if (!prime(q) || q == E.N)
      continue;
    int h = ::count(q);
    vector<int> tests;
    for (int l : {3, 5, 7, 11, 13})
      if (l > r && (q - 1) % l == 0 && h % l != 0)
        tests.push_back(l);
    vector<int> k(r);
    bool ok = true;
    for (int i = 0; i < r; ++i) {
      for (int j : {2, 4, 6})
        if (residue(denom(multiple(j, p[i])), q) &&
            residue(denom(multiple(j - 1, p[i])), q)) {
          k[i] = j;
          break;
        }
      if (!k[i])
        ok = false;
    }
    if (!ok)
      throw logic_error("no usable translate");
    vector<Column> columns;
    int det = witness(points, q, h, r, columns);
    if (det <= 0 || h % det)
      throw logic_error("invalid index");
    vector<vector<int>> u(r, vector<int>(r));
    auto inv = inverses(q);
    for (int j = 0; j < r; ++j) {
      auto x = combination(columns[j], p);
      if (residue(denom(x), q))
        throw logic_error("expected kernel point");
      for (int i = 0; i < r; ++i) {
        auto w = evaluate(x, p[i], k[i], q);
        u[i][j] = w.num * inv[w.den] % q;
      }
    }
    vector<int> sym(q);
    for (int i = 1; i < q; ++i) {
      R z = 2 * S(i, q);
      sym[i] = lroundl(z);
      rounding = max(rounding, fabsl(z - sym[i]));
    }
    if (rounding > 1e-9L)
      throw logic_error("cannot recognize half integers");
    groupcheck(E, q, h, sym, u, h / det);
    cout << "witness " << E.N << ' ' << q;
    for (auto &z : columns)
      for (int i = 0; i < r; ++i)
        cout << ' ' << z[i];
    for (int t : k)
      cout << ' ' << t;
    for (auto &row : u)
      for (int x : row)
        cout << ' ' << x;
    cout << '\n';
    for (int l : tests) {
      Quotient c(q, l, r);
      int A = 0, B = 0;
      for (int i = 1; i < q; ++i)
        A = (A + sym[i] * c.value(vector<int>(r, i), r)) % l;

      vector<int> idx(r);
      iota(idx.begin(), idx.end(), 0);
      do {
        vector<int> f(r);
        int sign = 1;
        for (int i = 0; i < r; ++i) {
          f[i] = u[i][idx[i]];
          for (int j = 0; j < i; ++j)
            if (idx[j] > idx[i])
              sign = -sign;
        }
        B += sign * c.value(f, r);
      } while (next_permutation(idx.begin(), idx.end()));
      B *= 2 * (h / det);
      for (int i = 1; i <= r; ++i)
        B = B * i % l;
      A = (A + l) % l;
      B = (B + l) % l;
      if ((A + (r % 2 ? -1 : 1) * B) % l != 0)
        throw logic_error("moment comparison failed");
      if (A == 0 && B == 0)
        ++zero;
      else if (A == B)
        ++positive;
      else if ((A + B) % l == 0)
        ++negative;
      else
        ++unknown;
      cout << E.N << " " << q << " " << l << " " << h << " " << A << " " << B
           << '\n';
    }
  }
  cout << "summary N=" << E.N << " equal=" << positive
       << " opposite=" << negative << " both_zero=" << zero
       << " different=" << unknown << " rounding=" << rounding << endl;
}
#ifndef BSD_MOMENT_LIB
int main() {
  compare({37, 0, -1, 0, 1, 5.98691729246392L}, {{0, 0, false}}, 151);
  compare({389, 1, -2, 0, 2, 4.98042512171011L}, {{0, 0, false}, {1, 0, false}},
          199);
  compare({5077, 0, -7, 6, 3, 4.151687983086933L},
          {{1, 0, false}, {2, 0, false}, {0, 2, false}}, 151);
}
#endif
