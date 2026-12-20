// Quadratic quotients in shifted-moments.md. Build next to moment-check.cc.
// g++ -O2 -std=c++20 quadratic-check.cc -lflint -lgmpxx -lgmp
#define BSD_MOMENT_LIB
#include "moment-check.cc"
#include <bit>
#include <map>

namespace {
using F = pair<int, int>;
constexpr F O{-1, 0};
void require(bool b, const char *why) {
  if (!b)
    throw logic_error(why);
}

struct Place {
  int p, index;
  vector<int> inv, chi;
  map<F, F> half;
  int mod(long t) const { return (t % p + p) % p; }
  F minus_point(F a) const {
    return a == O ? O : F{a.first, mod(-1 - a.second)};
  }
  int slope(F a, F b) const {
    auto [x, y] = a;
    auto [u, v] = b;
    require(a != O && b != O && a != minus_point(b), "vertical");
    return a == b ? mod((3L * x * x + 2 * curveB * x + curveC) *
                        inv[mod(2 * y + 1)])
                  : mod((y - v) * inv[mod(x - u)]);
  }
  F plus(F a, F b) const {
    if (a == O)
      return b;
    if (b == O)
      return a;
    if (a == minus_point(b))
      return O;
    int l = slope(a, b), x = mod(l * l - curveB - a.first - b.first);
    return {x, mod(-1 - a.second - l * (x - a.first))};
  }
  explicit Place(int q) : p(q), inv(inverses(q)), chi(q, -1) {
    int h = 1;
    half[O] = O;
    chi[0] = 0;
    for (int x = 0; x < p; ++x) {
      if (x)
        chi[x * x % p] = 1;
      for (int y = 0; y < p; ++y)
        if (!mod(y * y + y - x * x * x - curveB * x * x - curveC * x -
                 curveE)) {
          F a{x, y};
          half[plus(a, a)] = a;
          ++h;
        }
    }
    index = h / int(half.size());
    require(index * half.size() == size_t(h) &&
                (index == 1 || index == 2 || index == 4),
            "index");
  }
  F reduce(const Point &a) const {
    if (a.origin || !residue(a.x.get_den(), p))
      return O;
    auto rat = [&](const Rat &x) {
      return mod(residue(x.get_num(), p) * inv[residue(x.get_den(), p)]);
    };
    return {rat(a.x), rat(a.y)};
  }
  // Quadratic character of the normalized tangent/chord ratio at Q.
  // Return zero for a translate that meets a divisor or a cancelled zero.
  int push(F P, F Q, F S) const {
    if (S == O || S == P || S == Q || S == plus(P, Q))
      return 0;
    if (P == O || Q == O)
      return 1;
    if (plus(S, S) == P)
      return 0;
    F A = half.at(P), U = plus(S, minus_point(A)), V = plus(S, minus_point(P));
    auto line = [&](F a, F b) {
      return mod(Q.second - a.second - slope(a, b) * (Q.first - a.first));
    };
    return chi[line(U, U)] * chi[line(S, V)];
  }
};
using Places = vector<const Place *>;
int pair_bit(const Point &P, const Point &Q, const Places &places,
             const vector<Point> &translates) {
  int known = 0, successes = 0;
  for (const Point &S : translates) {
    int f = 1;
    for (auto v : places) {
      f *= v->push(v->reduce(P), v->reduce(Q), v->reduce(S));
      if (!f)
        break;
    }
    if (!f)
      continue;
    Point X = add(Q, neg(S));
    Int u = denom(X) * denom(add(P, neg(S))) * denom(add(X, P)) * denom(S);
    for (auto v : places)
      f *= v->chi[residue(u, v->p)];
    require(f && (!known || known == f), "translate dependence");
    known = f;
    if (++successes == 2)
      break;
  }
  require(successes == 2, "no two translates");
  return known < 0;
}

struct Count {
  long moduli = 0, paths = 0, nonzero = 0, paired = 0, paired_odd = 0, two = 0;
};
int regulator(const vector<Point> &sums, const Places &places,
              const vector<Point> &translates, Count &c) {
  int index = 1;
  for (auto v : places)
    index *= v->index;
  vector<int> kernel;
  for (int i = 0; i < int(sums.size()); ++i) {
    bool ok = true;
    for (auto v : places)
      ok &= v->half.contains(v->reduce(sums[i]));
    if (ok)
      kernel.push_back(i);
  }
  require(has_single_bit(kernel.size()) && kernel.size() * index >= sums.size(),
          "localization");
  if (kernel.size() * index != sums.size())
    return 0;
  if (kernel.size() == 1)
    return 1;
  if (kernel.size() != 4)
    return 0; // the remaining dimensions 1 and 3 are odd
  ++c.paired;
  int a = kernel[1], b = kernel[2];
  int val = pair_bit(sums[a], sums[b], places, translates);
  require(val == pair_bit(sums[b], sums[a], places, translates),
          "not symmetric");
  require(!pair_bit(sums[a], sums[a], places, translates) &&
              !pair_bit(sums[b], sums[b], places, translates),
          "not alternating");
  c.paired_odd += val;
  return val;
}

void run_case(Curve E, const vector<Point> &points) {
  curveB = E.b;
  curveC = E.c;
  curveE = E.e;
  const auto a = traces(E);
  Paths S(E, a);
  certify(S, a);
  vector<Point> sums(1 << E.r), translates;
  for (int i = 0; i < (1 << E.r); ++i)
    sums[i] = combination({i & 1, (i >> 1) & 1, (i >> 2) & 1}, points);
  for (int k = 1; k <= 24; ++k)
    for (auto &P : points) {
      translates.push_back(multiple(k, P));
      translates.push_back(neg(translates.back()));
    }
  vector<Place> primes;
  for (int q = 17; q <= 179; ++q)
    if (prime(q) && q != E.N)
      primes.emplace_back(q);
  map<int, Count> counts;
  Places places;
  auto visit = [&](auto &&self, size_t start, int d) -> void {
    if (d > 1 && d % 8 == 1) {
      Count &c = counts[int(places.size())];
      ++c.moduli;
      int pred;
      try {
        pred = regulator(sums, places, translates, c);
      } catch (const exception &e) {
        cerr << "N=" << E.N << " D=" << d << " " << e.what() << endl;
        throw;
      }
      long sum = 0;
      for (int t = 1; t < d; ++t) {
        int sign = 1;
        for (auto v : places)
          sign *= v->chi[t % v->p];
        if (!sign)
          continue;
        R two = 2 * S(t, d);
        require(two == roundl(two), "non-integral path");
        sum += sign * long(two);
        ++c.paths;
      }
      const int scale = 2 << E.r;
      if (sum % scale || ((sum / scale) % 2 != 0) != pred) {
        cerr << "N=" << E.N << " D=" << d << " sum=" << sum
             << " scale=" << scale << " expected parity=" << pred << endl;
        throw logic_error("wrong moment");
      }
      if (pred && !c.nonzero)
        cout << "first nonzero: N=" << E.N << " D=" << d << " 2S sum=" << sum
             << endl;
      c.nonzero += pred;
      for (auto v : places)
        if (v->index == 4) {
          ++c.two;
          break;
        }
    }
    for (size_t i = start; i < primes.size() && d * primes[i].p <= 125000;
         ++i) {
      places.push_back(&primes[i]);
      self(self, i + 1, d * primes[i].p);
      places.pop_back();
    }
  };
  visit(visit, 0, 1);
  for (auto [k, c] : counts)
    cout << "N=" << E.N << " primes=" << k << " moduli=" << c.moduli
         << " paths=" << c.paths << " nonzero=" << c.nonzero
         << " paired=" << c.paired << " paired_odd=" << c.paired_odd
         << " split=" << c.two << endl;
}
} // namespace
int main() {
  run_case({37, 0, -1, 0, 1, 5.98691729246392L}, {{0, 0, false}});
  run_case({389, 1, -2, 0, 2, 4.98042512171011L},
           {{0, 0, false}, {1, 0, false}});
  run_case({5077, 0, -7, 6, 3, 4.151687983086933L},
           {{1, 0, false}, {2, 0, false}, {0, 2, false}});
}
