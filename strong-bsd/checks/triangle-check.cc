// Interval tests for selmer-triangle.md. Read triangle-traces.py on stdin.
#define BSD_RADII_LIB
#include "descent-radii.cc"
#include <array>
#include <cstdint>
#include <numeric>

namespace {
using S128 = __int128;
using U128 = unsigned __int128;
constexpr int L = 300000000;
constexpr int cutoff = 1060000;
constexpr long unit = 1L << 62;
constexpr long scale = 1L << 40;
constexpr Curve curve{767228811, -1, 220, 380, 2, 0};

void require(bool value, const char *msg) {
  if (!value)
    throw logic_error(msg);
}

long trace(int p) {
  unsigned char s[4];
  require(bool(cin.read(reinterpret_cast<char *>(s), 4)), "short trace stream");
  long a = s[0] + 256L * s[1] + 65536L * s[2] + 16777216L * s[3];
  if (a >= (1L << 31))
    a -= 1L << 32;
  require(a * a <= 4L * p, "Hasse bound");
  if (p == 3 || p == 255742937)
    require(a == (p == 3 ? -1 : 1), "bad-prime sign");
  if (p <= 211) {
    vector<int> squares(p);
    for (int y = 0; y < p; ++y)
      ++squares[(y * y + y) % p];
    int t = p;
    for (int x = 0; x < p; ++x)
      t -= squares[(x * x * x - x * x + 220 * x + 380) % p];
    require(t == a, "early point count");
  }
  return a;
}

// An unvisited cell is zero at a prime or holds a prime divisor.
// A visited cell holds the Hecke coefficient.
vector<int> coefficients(int bound) {
  vector<int> a(bound + 1);
  for (int p = 2; p * p <= bound; ++p)
    if (!a[p])
      for (int n = p * p; n <= bound; n += p)
        if (!a[n])
          a[n] = p;
  a[1] = 1;
  int count = 0;
  for (int n = 2; n <= bound; ++n) {
    int p = a[n];
    if (!p) {
      a[n] = int(trace(n));
      ++count;
      continue;
    }
    int m = n / p;
    long v = long(a[p]) * a[m];
    if (m % p == 0 && curve.N % p)
      v -= long(p) * a[m / p];
    require(-2L * n <= v && v <= 2L * n, "Hecke bound");
    a[n] = int(v);
  }
  cout << "Read " << count << " prime traces through " << bound << endl;
  return a;
}

Ball period() {
  Ball x = root(curve, -4, -2);
  Ball s = sqrt_ball(3 * x * x - 2 * x + 220);
  Ball k = sqrt_ball((2 + (3 * x - 1) / s) / 4);
  Ball agm;
  arb_agm(agm.x, Ball(1).x, k.x, precision);
  Ball omega = circle() / (sqrt_ball(s) * agm);
  check_lt(Ball(998969365459L) / 1000000000000L, omega);
  check_lt(omega, Ball(998969365460L) / 1000000000000L);
  omega.print("real period");
  return omega;
}

Ball point_regulator() {
  precision = 4096;
  Ball h = height(curve, 0, -309), k = height(curve, 1, -309);
  Ball u = (height(curve, 25, -309) - h - k) / 2, reg = h * k - u * u;
  check_lt(2, h);
  check_lt(2, k);
  check_lt((h + k + 2 * magnitude(u)) / 4, 2);
  check_lt(0, reg);
  h.print("first height");
  k.print("second height");
  u.print("pairing");
  reg.print("regulator of the two points");
  precision = 1024;
  return reg;
}

void central_value(const vector<int> &a) {
  // Positive sign. Since a_n/n has absolute value at most 2,
  // the tail after 225000 is bounded by 4 exp(-45) * 10000.
  constexpr int stop = 225000;
  Ball alpha = 2 * circle() / sqrt_ball(curve.N), h, power = 1, sum;
  check_lt(45, stop * alpha);
  arb_exp(h.x, (-1 * alpha).x, precision);
  check_lt(h, Ball(9999) / 10000);
  for (int n = 1; n <= stop; ++n) {
    power = power * h;
    if (a[n])
      sum = sum + (power * a[n]) / n;
  }
  Ball central = 2 * sum;
  arb_add_error_2exp_si(central.x, -40);
  central.print("central value");
  check_lt(magnitude(central), Ball(1) / 1000);
}

Ball leading_coefficient(const vector<int> &a) {
  constexpr int terms = 128;
  Ball alpha = 2 * circle() / sqrt_ball(curve.N), gamma, zeta, sum;
  check_lt(Ball(1) / 5000, alpha);
  check_lt(238, cutoff * alpha);
  check_lt(cutoff * alpha, 250);
  arb_const_euler(gamma.x, precision);
  arb_zeta_ui(zeta.x, 2, precision);
  for (int n0 = 1; n0 <= cutoff;) {
    const int last = min(cutoff, n0 + n0 / 16);
    Ball x = n0 * alpha, l = log_ball(x) + gamma;
    Ball h = (l * l + zeta) / 2, g = l, v = 1, ex;
    // H(x), x H'(x) and exp(-x).
    for (int j = 1; j <= 1200; ++j) {
      v = v * (-1 * x) / j;
      g = g + v / j;
      h = h + v / (j * j);
    }
    arb_add_error_2exp_si(h.x, -800);
    arb_add_error_2exp_si(g.x, -800);
    arb_exp(ex.x, (-1 * x).x, precision);
    array<Ball, terms> t;
    for (int j = 0; j < terms; ++j) {
      t[j] = h;
      h = (g - j * h) / (j + 1);
      g = (ex - j * g) / (j + 1);
      ex = ex * (-1 * x) / (j + 1);
    }
    precision = 480;
    for (int n = n0; n <= last; ++n)
      if (a[n]) {
        Ball r = Ball(n - n0) / n0, y = t.back();
        for (int j = terms - 2; j >= 0; --j)
          arb_fma(y.x, y.x, r.x, t[j].x, precision);
        arb_add_error_2exp_si(y.x, -369);
        arb_div_ui(y.x, y.x, n, precision);
        arb_addmul_si(sum.x, y.x, a[n], precision);
      }
    precision = 1024;
    n0 = last + 1;
  }
  Ball value = 2 * sum;
  arb_add_error_2exp_si(value.x, -330);
  value.print("half second derivative");
  return value;
}

string str128(S128 x) {
  if (x < 0)
    return "-" + str128(-x);
  string s;
  do {
    s.push_back(char('0' + x % 10));
    x /= 10;
  } while (x);
  reverse(s.begin(), s.end());
  return s;
}

struct Twist {
  int d;
  long q;
  unsigned long weight = unit;
  S128 total = 0;
  vector<int> chi;
  Twist(int d, long q) : d(d), q(q), chi(d) {
    for (int i = 0; i < d; ++i)
      chi[i] = mpz_jacobi(mpz_class(i).get_mpz_t(), mpz_class(d).get_mpz_t());
  }
  void add_term(int n, long coeff) {
    weight = static_cast<unsigned long>((U128(weight) * q) >> 62);
    total += S128(weight) * (coeff * chi[n % d]);
  }
  void report() const {
    cout << "D=" << d << " W=" << q << " total=" << str128(total) << endl;
  }
};
void check_twists(const vector<int> &a) {
  Twist s(43 * 59, 4611685606086253556L), t(43 * 83, 4611685725317421144L);
  for (int n = 1; n <= L; ++n) {
    long z;
    if (-8388608 < a[n] && a[n] < 8388608)
      z = long(a[n]) * scale / n;
    else
      z = long((S128(a[n]) * scale) / n);
    s.add_term(n, z);
    t.add_term(n, z);
  }
  s.report();
  t.report();
}
} // namespace

int main(int argc, char **argv) {
  static_assert(sizeof(long) >= 8);
  try {
    bool short_run = argc == 2 && string(argv[1]) == "--leading-only";
    require(argc == 1 || short_run, "expected --leading-only or no argument");
    cin.exceptions(ios::badbit);
    cin.tie(nullptr);
    auto omega = period(), reg = point_regulator();
    auto a = coefficients(short_run ? cutoff : L);
    if (!short_run) {
      require(cin.peek() == char_traits<char>::eof(), "extra trace data");
      check_twists(a);
    }
    central_value(a);
    Ball lead = leading_coefficient(a);
    Ball ratio = lead / (omega * reg);
    ratio.print("analytic quotient");
    Ball err = 1;
    for (int i = 0; i < 90; ++i)
      err = err / 10;
    check_lt(magnitude(ratio - 4), err);
    check_lt(magnitude(4 / ratio - 1), err);
    cout << "Both strict error tests passed" << endl;
  } catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
  }
}
