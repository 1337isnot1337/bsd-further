#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using ll = long long;
int main() {
  ll pairs = 0, moments = 0, fft = 0;
  for (auto [N, b, c, d] : vector<array<int, 4>>{
           {37, 0, -1, 0}, {389, 1, -2, 0}, {5077, 0, -7, 6}}) {
    for (int p = 3; p < 160; p += 2) {
      bool prime = N % p;
      for (int j = 2; j * j <= p; j++)
        if (p % j == 0)
          prime = false;
      if (!prime)
        continue;
      vector<int> inert(p + 1);
      int count = 1, B = 1, l = 0;
      for (int x = 0; x < p; ++x) {
        int r = 0;
        for (int y = 0; y < p; y++)
          r += (y * y + y - ((x + b) * x + c) * x - d) % p == 0;
        count += r;
        B += r == 1;
        l += inert[x] = r == 0;
      }
      int a = p + 1 - count;
      assert(2 * l == p + 1 + a - B);
      if (l < 3 || 3 * l < p || 3 * l > 2 * p)
        continue;
      ll beta = p + 1 + a, tau = (p + 1) * (p + 1) + (2 * p + 1) * a + 1;
      auto K = [&](int i, int j) -> ll {
        int A = i < 0 ? p + 1 : 1, H = i < 0 ? l : inert[i];
        int C = j < 0 ? p + 1 : 1, D = j < 0 ? l : inert[j];
        int Q = i < 0 ? D : j < 0 ? H : i == j ? H : 0;
        return 1LL * l * A * C - beta * (H * C + D * A) + tau * Q;
      };
      ll sum = 0;
      for (int i = 0; i <= p; i++)
        for (int j = 0; j <= p; j++) {
          sum += K(i, j);
          if (!inert[i] && !inert[j])
            assert(K(i, j) == l);
          if (!inert[j])
            assert(K(-1, j) == -l * a);
          ++pairs;
        }
      assert(sum == K(-1, -1) && sum == (1 - a) * l);
      for (int j = -1; j <= p; ++j)
        for (int k = -1; k <= p; k++) {
          ll act = K(-1, j);
          for (int i = 0; i <= p; i++)
            act += (k < 0 || k == i ? p - 1 : -1) * K(i, j);
          assert(act == p * K(k, j));
          ++fft;
        }
      if (p < 25)
        for (int lev = 2; lev <= 3; lev++) {
          int lift = lev == 2 ? p : p * p;
          ll diagSum = 0;
          for (int i = 0; i < (p + 1) * lift; i++)
            for (int j = 0; j < (p + 1) * lift; j++)
              if (i == j && inert[i % (p + 1)])
                diagSum += count;
          assert(diagSum == 1LL * count * l * lift);
        }
      ++moments;
    }
  }
  cout << "curve-primes " << moments << " projective pairs " << pairs
       << " character sums " << fft << "\n";
}
