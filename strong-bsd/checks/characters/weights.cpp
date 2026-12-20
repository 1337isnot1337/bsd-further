#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int main() {
  int cases = 0;
  long long total = 0;
  for (int r = 2; r <= 101; r++)
    for (int b = 1; b <= 32; b++) {
      int q = r / 2, eta = (r & 1) ? -1 : 1,
          d = 2 + countr_zero(unsigned(b * q)), k = d + 1, n = 1 << k,
          h = b - eta * ((b * q) >> (d - 2));
      vector<long long> z(n), lin(k);
      long long ranks = 0;
      for (int s = 0; s < n; s++) {
        z[s] = (popcount(unsigned(s % (n / 2))) % 2 ? -1 : 1) *
               (s >= n / 2 ? h : b);
        ranks += z[s] * (s ? ((r + popcount(unsigned(s))) % 2) : r);
        for (int j = 0; j < k; j++)
          if (s >> j & 1)
            lin[j] += z[s];
      }
      assert(z[0] == b && ranks == 0);
      for (auto x : lin)
        assert(x == 0);
      for (int l = 1; l < n; l *= 2)
        for (int j = 0; j < n; j += 2 * l)
          for (int i = j; i < j + l; i++) {
            auto t = z[i];
            z[i] += z[i + l];
            z[i + l] = t - z[i + l];
          }
      int nz = 0;
      for (int i = 0; i < n; i++)
        if (z[i]) {
          nz++;
          assert((i % (n / 2)) == (n / 2 - 1));
        }
      assert(nz == 2 && z[n - 1] == 4 * eta * b * q && z[n - 3] == 0 &&
             z[0] == 0);
      for (int j = 0; j < k; j++)
        assert(z[1 << j] == 0);
      ++cases;
      total += n;
    }
  cout << cases << " cases " << total << " vertices" << endl;
}
