#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>
using namespace std;
int main() {
  for (int p : {19, 23, 31, 43, 47, 59, 67, 71}) {
    vector<int> chi(p, -1);
    chi[0] = 0;
    for (int i = 1; i < p; i++)
      chi[i * i % p] = 1;
    auto t = [&](int a, int b, int c, int d) {
      int r = -1;
      for (int x = 0; x < p; ++x)
        r -= chi[(x - a + p) * (x - b + p) * (x - c + p) * (x - d + p) % p];
      return r;
    };
    for (int u = 3; u < p; ++u)
      for (int v = u + 1; v < p; v++)
        for (int w = v + 1; w < p; w++) {
          int a = t(0, 1, 2, u), b = t(0, 1, v, w), c = t(2, u, v, w);
          auto inv = [&](int x) {
            x = (x % p + p) % p;
            for (int m = 1; m < p; m++)
              if (m * x % p == 1)
                return m;
            return 0;
          };
          auto jinv = [&](int u, int v) {
            int z = u * (1 - v) * inv((1 - u) * v) % p;
            z = (z + p) % p;
            int r = (z * z - z + 1) % p;
            return (((256 * r % p) * r % p) * r % p) *
                   inv(z * z % p * ((1 - z) * (1 - z) % p)) % p;
          };
          if (a != -b || jinv(2, u) != jinv(v, w))
            continue;
          if (a == 0 || b == 0 || c == 0)
            continue;
          if (a + c == 0)
            swap(b, c);
          if (b + c == 0) {
            swap(a, c);
            swap(a, b);
          }
          if (a != -b || abs(a) == abs(c))
            continue;
          int f = p - a * a / 4;
          bool sf = true;
          for (int i = 2; i * i <= f; i++)
            if (f % (i * i) == 0)
              sf = false;
          if (!sf)
            continue;
          cout << p << " " << u << " " << v << " " << w << " " << t(0, 1, 2, u)
               << " " << t(0, 1, v, w) << " " << t(2, u, v, w) << " f=" << f
               << endl;
          break;
        }
  }
}
