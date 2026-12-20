#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <gsl/gsl_sf_expint.h>
#include <vector>
using namespace std;
using R = long double;
const int B = 48000;
int sp[B + 1], a[B + 1], sq[B + 1];
int leg(int n, int p) {
  int y = 1, x = (n % p + p) % p;
  if (!x)
    return 0;
  for (int e = (p - 1) / 2; e; e >>= 1, x = int(1LL * x * x % p))
    if (e & 1)
      y = int(1LL * x * y % p);
  return y == 1 ? 1 : -1;
}
int chi(int d, int n) {
  int s = 1;
  while (n > 1) {
    int p = sp[n];
    s *= p == 2 ? ((abs(d) % 8 == 1 || abs(d) % 8 == 7) ? 1 : -1) : leg(d, p);
    n /= p;
  }
  return s;
}
int main() {
  for (int p = 2; p <= B; p++)
    if (!sp[p]) {
      for (int i = p; i <= B; i += p)
        if (!sp[i])
          sp[i] = p;
      if (p == 2) {
        a[2] = -2;
        continue;
      }
      fill(sq, sq + p, -1);
      sq[0] = 0;
      for (int i = 1; i <= p / 2; i++)
        sq[1LL * i * i % p] = 1;
      int t = 0;
      for (long long x = 0; x < p; x++)
        t -= sq[((4 * x * (x + 2) * (x - 1) + 1) % p + p) % p];
      a[p] = t;
    }
  a[1] = 1;
  for (int n = 2; n <= B; n++) {
    int p = sp[n];
    if (p == n)
      continue;
    a[n] = a[n / p] * a[p] -
           ((p != 389 && (n / p) % p == 0) ? p * a[n / p / p] : 0);
  }
  printf("a_2=%d a_3=%d a_389=%d\n", a[2], a[3], a[389]);
  for (const auto pair :
       vector<pair<int, int>>{{-7, 29}, {-7, -23}, {-7, 37}, {-7, 41}}) {
    auto [d, e] = pair;
    if (chi(d, 389) != (d < 0 ? 1 : -1) || chi(e, 389) != (e < 0 ? 1 : -1))
      continue;
    vector<std::pair<int, R>> roots;
    R tail = 0;
    R lc = 0, U = 0, err = 0;
    for (int D : {1, d, e, d * e}) {
      int r = D == 1 ? 2 : (D == d * e ? 0 : 1);
      int sign = r == 1 ? -1 : 1;
      R alpha = sqrtl(389) * abs(D) / (2 * acosl(-1));
      vector<int> c(B + 1);
      for (int n = 1; n <= B; n++)
        c[n] = a[n] * chi(D, n);
      R last = 0;
      for (int steps : {1024, 2048}) {
        R saved[2049];
        R sum = 0, sum2 = 0, s0 = 0;
        R vmax = logl(55 * alpha), dv = vmax / steps;
        for (int j = 0; j <= steps; j++) {
          R v = dv * j, u = expl(v), s = u / alpha, z = expl(-s), f = 0;
          for (int n = min(B, int(54 / s)); n >= 1; n--)
            f = (f + c[n]) * z;
          R h =
              (j == 0 || j == steps ? 1 : (j % 2 ? 4 : 2)) * dv / 3 * f * s * 2;
          s0 += h;
          saved[j] = h;
          R q = (r == 2 ? v * v / 2 : r ? v : 1) * h;
          sum += q;
          sum2 += q * v * v / ((r + 1) * (r + 2));
        }
        if (steps == 2048) {
          R V = sum2 / sum;
          U += sign * V;
          err += 8 * powl(V, 1.5L);
          auto fun = [&](R y) {
            R total = 0;
            for (int i = 0; i <= steps; i++) {
              R angle = y * i * dv;
              total += saved[i] * (r == 1 ? sinl(angle) : cosl(angle));
            }
            return total;
          };
          R prev = 0.001L, fp = fun(prev), rem = V;
          int ct = 0;
          for (int a = 1; a <= 800; a++) {
            R end = 0.02L * a, h = fun(end);
            if (h * fp < 0) {
              R l = prev, rgt = end;
              for (int j = 0; j < 52; j++) {
                R mid = (l + rgt) / 2;
                if (fun(mid) * fp < 0)
                  rgt = mid;
                else
                  l = mid;
              }
              R z = (l + rgt) / 2;
              roots.push_back({sign, z});
              rem -= 1 / (z * z);
              ct++;
            }
            prev = end;
            fp = h;
          }
          printf("found=%d rem=%.8Lf ", ct, rem);
          tail += 8 * rem / 16;
          printf("D=%d sign=%d rank=%d C=%.13Lf change=%.3Le sum_2=%.7Lf "
                 "0th=%.4Le\n",
                 D, sign, r, sum, fabsl(sum - last), V, s0);
          lc += sign * logl(sum);
        }
        last = sum;
      }
    }
    printf("log ratio=%.11Lf sum2=%.10Lf, const=%.4Lf\n", lc, U, err);
    for (R T : {6.L, 8.L, 9.L, 10.L, 10.75L}) {
      R W = 0, Wa = 0;
      for (int p = 2; p <= B && logl(p) < T; p++)
        if (sp[p] == p) {
          R x = a[p], y = 2;
          int w = (1 - chi(d, p)) * (1 - chi(e, p));
          for (int j = 1; j * logl(p) < T; j++) {
            R h = x / (j * powl(p, j)) * powl(1 - j * logl(p) / T, 2);
            W += j % 2 ? w * h : 0;
            Wa += h * (1 - powl(chi(d, p), j) - powl(chi(e, p), j) +
                       powl(chi(d * e, p), j));
            R next = x * a[p] - (p == 389 ? 0 : y * p);
            y = x;
            x = next;
          }
        }
      R fix = W - lc - 2 * U / T / T;
      for (auto [sg, z] : roots) {
        R x = T * z;
        fix +=
            sg * 2 * (cosl(x) - x * sinl(x) + x * x * gsl_sf_Ci(x)) / (x * x);
      }
      printf("after=%.7Lf bound=%.7Lf ", fix, tail / T / T / T);
      printf("T=%.2Lf W=%.10Lf sparse=%.3Le err=%.8Lf corrected=%.8Lf "
             "bound=%.8Lf\n",
             T, W, W - Wa, W - lc, W - lc - 2 * U / T / T, err / T / T / T);
    }
  }
}
