#include <cassert>
#include <cstdio>
#include <gmpxx.h>
#include <vector>
using Z = mpz_class;
using namespace std;
int main() {
  const int M = 7, N = 2 * M * M * M + 2 * M;
  vector<Z> fac(3 * N + 2, 1);
  for (int j = 1; j < (int)fac.size(); j++)
    fac[j] = fac[j - 1] * j;
  for (auto [a, b] : vector<pair<int, int>>{{1, 1}, {2, 1}, {1, 2}}) {
    vector<Z> P(N + 1);
    for (int k = 1; k <= N; k++) {
      Z val = 0;
      for (int j = 1; j <= k; j++) {
        Z c;
        mpz_divexact(c.get_mpz_t(), fac[3 * k].get_mpz_t(),
                     fac[3 * (k - j)].get_mpz_t());
        mpz_divexact(c.get_mpz_t(), c.get_mpz_t(), fac[2 * j + 1].get_mpz_t());
        if (a == 2)
          c <<= j - 1;
        if (j != k)
          c *= P[k - j];
        else
          c *= k;
        if (j % 2)
          val += c;
        else
          val -= c;
      }
      P[k] = b * val;
    }
    for (int m = 1; m <= M; m++) {
      int l = 2 * m * m * m;
      vector<vector<Z>> B(m, vector<Z>(m));
      for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++) {
          int k = l + i + j;
          mpz_divexact(B[i][j].get_mpz_t(),
                       fac[3 * (l + 2 * m - 2)].get_mpz_t(),
                       fac[3 * k].get_mpz_t());
          B[i][j] *= P[k];
        }
      int neg = 0;
      Z prev = 1;
      for (int k = 0; k < m; k++) {
        Z cur = B[k][k];
        assert(cur != 0);
        neg += sgn(cur) != sgn(prev);
        for (int i = k + 1; i < m; i++)
          for (int j = k + 1; j < m; j++) {
            Z v = B[i][j] * cur - B[i][k] * B[k][j];
            assert(mpz_divisible_p(v.get_mpz_t(), prev.get_mpz_t()));
            mpz_divexact(B[i][j].get_mpz_t(), v.get_mpz_t(), prev.get_mpz_t());
          }
        prev = cur;
      }
      printf("%d/%d m=%d neg=%d\n", a, b, m, neg);
      fflush(stdout);
    }
  }
}
