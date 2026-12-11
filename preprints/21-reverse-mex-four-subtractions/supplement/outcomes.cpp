// Independent outcome-only check. C++17 with unsigned __int128 (GCC or Clang).
// One bit per older outcome, bit (s-1) says the option s is losing.
// A missing option cannot be losing, so the initial register is zero.
// No floating point, hashing, period cap or heuristic repeat detection.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = unsigned __int128;
using Size = std::uint64_t;
static constexpr Size max_safe = Size{1} << 50;

int main(int argc, char **argv) {
    const int D = argc == 2 ? std::stoi(argv[1]) : 96;
    if (D < 4 || D > 96 || argc > 2) throw std::invalid_argument("bound must be in 4..96");
    Size count = 0, defective = 0, excess = 0, bestH = 0, bestP = 1, largest = 0, ties = 0;
    std::vector<unsigned char> z;
    for (int d = 4; d <= D; ++d)
    for (int a = 1; a < d-2; ++a)
    for (int b = a+1; b < d-1; ++b)
    for (int c = b+1; c < d; ++c) {
        if (std::gcd(std::gcd(a,b),std::gcd(c,d)) != 1) continue;
        ++count;
        const Bits keep = (Bits{1} << d) - 1;
        Bits mask = 0;
        for (int s : {a,b,c,d}) mask |= Bits{1} << (s-1);
        auto next = [=](Bits w) {return ((w << 1) | ((w & mask) == 0)) & keep;};

        // Floyd's cycle algorithm. Only the cycle is tested. Its phase is irrelevant.
        Bits slow = 0, fast = 0;
        Size steps = 0;
        do {
            slow = next(slow);
            fast = next(next(fast));
            if (++steps >= max_safe) throw std::overflow_error("unfinished search");
        } while (slow != fast);
        z.clear();
        do {
            z.push_back((slow & mask) == 0);
            slow = next(slow);
        } while (slow != fast);
        const Size p = z.size();
        if (p > steps) throw std::logic_error("cycle length");
        largest = std::max(largest,p);
        for (int i = 0; i < 2*d; ++i) {
            const auto bit = z[i];
            z.push_back(bit);
        }

        Size h = 0, e = 0, tminus = 0, tplus = 0;
        for (Size i = d; i < d+p; ++i) {
            const int A = z[i+a] + z[i+b] + z[i+c] + z[i+d];
            const int B = z[i-a] + z[i-b] + z[i-c] + z[i-d];
            if ((B==0) != bool(z[i]) || (B==4 && A!=4) || (z[i] && A))
                throw std::logic_error("zero recurrence or containment");
            h += !z[i] && !A;
            e += A==4 && B!=4;
            tminus += B==3;
            tplus += A==3;
        }
        if (tminus != tplus + h + 3*e || ((h==0) != (tminus==tplus)))
            throw std::logic_error("balance identity");
        defective += h>0;
        excess += e>0;
        if (Bits{bestH}*p < Bits{bestP}*h) {
            bestH=h; bestP=p; ties=0;
            std::cout << "record " << a << ',' << b << ',' << c << ',' << d
                      << " h=" << h << " p=" << p << '\n';
        }
        if (Bits{bestH}*p == Bits{bestP}*h) ++ties;
    }
    std::cout << "d<=" << D << " primitive=" << count << " h>0=" << defective
              << " e>0=" << excess << " max_outcome_period=" << largest
              << " max_h/p=" << bestH << '/' << bestP << " attaining=" << ties << '\n';
}
