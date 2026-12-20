// Interval checks for the two curves in descent-radii.md.
// Uses FLINT Arb, GMP, and the coefficient recurrence from fricke-check.cc.
#define BSD_CHECK_LIB
#include "fricke-check.cc"
#include <flint/arb.h>
#include <gmpxx.h>

static long precision = 1024;

struct Ball {
  arb_t x;
  Ball(long v = 0) {
    arb_init(x);
    arb_set_si(x, v);
  }
  Ball(const Ball &b) {
    arb_init(x);
    arb_set(x, b.x);
  }
  Ball &operator=(const Ball &b) {
    arb_set(x, b.x);
    return *this;
  }
  ~Ball() { arb_clear(x); }
  void print(const char *label) const {
    cout << label << ' ' << flush;
    arb_printn(x, 94, 0);
    cout << endl;
  }
};
static Ball operator+(const Ball &u, const Ball &v) {
  Ball b;
  arb_add(b.x, u.x, v.x, precision);
  return b;
}
static Ball operator-(const Ball &u, const Ball &v) {
  Ball b;
  arb_sub(b.x, u.x, v.x, precision);
  return b;
}
static Ball operator*(const Ball &u, const Ball &v) {
  Ball b;
  arb_mul(b.x, u.x, v.x, precision);
  return b;
}
static Ball operator/(const Ball &u, const Ball &v) {
  Ball b;
  arb_div(b.x, u.x, v.x, precision);
  return b;
}
static Ball magnitude(const Ball &u) {
  Ball b;
  arb_abs(b.x, u.x);
  return b;
}
static Ball log_ball(const Ball &u) {
  Ball b;
  arb_log(b.x, u.x, precision);
  return b;
}
static Ball sqrt_ball(const Ball &u) {
  Ball b;
  arb_sqrt(b.x, u.x, precision);
  return b;
}
static Ball circle() {
  Ball b;
  arb_const_pi(b.x, precision);
  return b;
}
static void check_lt(const Ball &u, const Ball &v) {
  if (!arb_lt(u.x, v.x))
    throw logic_error("strict interval test failed");
}

// Isolate each of the three roots of 4x^3+4Bx^2+4Cx+4E_0+1 in
// a specified half-integer interval by exact bisection.
static Ball root(Curve e, long a, long b) {
  mpz_class den = 2, lo = a, hi = b;
  auto sign_at = [&](const mpz_class &x) {
    mpz_class n = 4*x*x*x + 4*e.b*x*x*den + 4*e.c*x*den*den
                + (4*e.e+1)*den*den*den;
    return sgn(n);
  };
  int side = sign_at(lo);
  if (side == 0 || side != -sign_at(hi) || a >= b)
    throw logic_error("bad root bracket");
  for (int i = 0; i < 400; ++i) {
    mpz_class mid = lo + hi;
    den *= 2;
    lo *= 2;
    hi *= 2;
    if (sign_at(mid) == side)
      lo = mid;
    else
      hi = mid;
  }
  Ball z;
  if (arb_set_str(z.x, lo.get_str().c_str(), precision))
    throw logic_error("cannot read integer");
  arb_mul_2exp_si(z.x, z.x, -401);
  arb_add_error_2exp_si(z.x, -400);
  return z;
}
#ifndef BSD_RADII_LIB
static Ball real_period(Curve e) {
  Ball a = e.N == 389 ? root(e, 1, 2) : root(e, 3, 4);
  Ball b = e.N == 389 ? root(e, 0, 1) : root(e, 2, 3);
  Ball c = e.N == 389 ? root(e, -6, -4) : root(e, -8, -6);
  check_lt(c, b);
  check_lt(b, a);
  Ball x = sqrt_ball(a-c), y = sqrt_ball(a-b), agm;
  arb_agm(agm.x, x.x, y.x, precision);
  return 2*circle()/agm;
}

#endif

// Canonical logarithmic x-height, using the homogeneous duplication
// polynomials. On these models the rational coordinates never cancel.
static Ball height(Curve e, int x0, long tail_exp = -311) {
  const long d = 4*e.e+1;
  Ball size = max(1, abs(x0));
  Ball x = x0/size, z = 1/size, h = log_ball(size);
  for (int i = 1; i <= 156; ++i) {
    Ball xx = x*x, xz = x*z, zz = z*z;
    Ball f = xx*xx - 2*e.c*xx*zz - 2*d*xz*zz
             + (e.c*e.c-e.b*d)*zz*zz;
    Ball g = 4*xx*xz + 4*e.b*xx*zz + 4*e.c*xz*zz + d*zz*zz;
    arb_max(size.x, magnitude(f).x, magnitude(g).x, precision);
    x = f/size;
    z = g/size;
    Ball term = log_ball(size);
    arb_mul_2exp_si(term.x, term.x, -2*i);
    h = h + term;
  }
  arb_add_error_2exp_si(h.x, tail_exp);
  return h;
}
#ifndef BSD_RADII_LIB
static Ball regulator(Curve e) {
  precision = 3072;
  const bool two = e.N == 389;
  Ball a = height(e, two ? 0 : 1), b = height(e, two ? 1 : 2);
  Ball u = (height(e, two ? -2 : -3)-a-b)/2;
  Ball det = a*b-u*u, cover = a+b+2*magnitude(u);
  if (!two) {
    Ball c = height(e, 0);
    Ball v = (height(e, 3)-a-c)/2, w = (height(e, -1)-b-c)/2;
    det = c*det + 2*u*v*w - a*w*w - b*v*v;
    cover = cover + c + 2*(magnitude(v)+magnitude(w));
  }
  cover = cover/4;
  cover.print("cover bound");
  check_lt(cover, two ? Ball(1)/4 : Ball(1));
  check_lt(0, det);
  precision = 1024;
  return det;
}

// Integrate the coefficient of s^r in the rapidly convergent half of
// the functional equation. No numerical zero search is used.
static Ball leading(Curve e) {
  const int cutoff = e.N == 389 ? 720 : 2600;
  auto coeff = traces(e);
  if (coeff.at(e.N) != (e.r == 2 ? 1 : -1))
    throw logic_error("unexpected functional sign");
  Ball alpha = 2*circle()/sqrt_ball(e.N), gamma, zeta2, zeta3, sum;
  check_lt(Ball(2)/25, alpha);
  check_lt(220, alpha*cutoff);
  check_lt(alpha*cutoff, 250);
  arb_const_euler(gamma.x, precision);
  arb_zeta_ui(zeta2.x, 2, precision);
  arb_zeta_ui(zeta3.x, 3, precision);
  const int terms = 1200;
  vector<Ball> inverse_powers(terms);
  for (long j = 1; j <= terms; ++j)
    inverse_powers[j-1] = Ball(1)/(j*j*j*(e.r == 2 ? 1 : j));
  for (int n = 1; n <= cutoff; ++n) {
    if (!coeff.at(n))
      continue;
    Ball x = n*alpha, t = gamma + log_ball(x);
    Ball g = e.r == 2 ? (t*t+zeta2)/2
                      : (-1*t*t*t-3*t*zeta2-2*zeta3)/6;
    Ball low;
    for (long j = terms; j >= 1; --j) {
      arb_mul(low.x, low.x, x.x, precision);
      arb_div_ui(low.x, low.x, j, precision);
      arb_sub(low.x, inverse_powers[j-1].x, low.x, precision);
    }
    arb_add_error_2exp_si(low.x, -800);
    sum = sum + coeff[n]*(g/x + (e.r == 2 ? -1 : 1)*low);
  }
  Ball c = 2*alpha*sum;
  arb_add_error_2exp_si(c.x, -300);
  check_lt(0, c);
  return c;
}
static void certify_curve(Curve e) {
  cout << "conductor " << e.N << endl;
  Ball reg = regulator(e), omega = real_period(e), c = leading(e);
  reg.print("regulator");
  omega.print("full period");
  c.print("leading coefficient");
  Ball ratio = reg*omega/c, inverse = c/(reg*omega), eps;
  ratio.print("period times regulator / leading coefficient");
  inverse.print("reciprocal");
  arb_ui_pow_ui(eps.x, 10, 90, precision);
  eps = 1/eps;
  check_lt(magnitude(ratio-1), eps);
  check_lt(magnitude(inverse-1), eps);
  cout << "both absolute errors below 10^-90" << endl;
}
int main() {
  static_assert(sizeof(long) >= 8);
  certify_curve({389, 1, -2, 0, 2, 0});
  certify_curve({5077, 0, -7, 6, 3, 0});
  flint_cleanup();
}
#endif
