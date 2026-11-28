// Invert a square ternary matrix in blocks of five pivots. Input and output
// each store, per row, the nonzero mask then the negative mask as 64-bit words.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>

using Bits = std::uint64_t;
struct Word { Bits pos = 0, neg = 0; };

static Word add(Word a, Word b) {
    Bits av = a.pos | a.neg, bv = b.pos | b.neg;
    return {(a.pos & ~bv) | (b.pos & ~av) | (a.neg & b.neg),
            (a.neg & ~bv) | (b.neg & ~av) | (a.pos & b.pos)};
}
static int entry(const Word* row, int col) {
    Word x = row[col / 64];
    return ((x.pos >> (col % 64)) & 1) + 2 * ((x.neg >> (col % 64)) & 1);
}
static void combine(Word* dst, const Word* base, const Word* pivot,
                    int from, int length, bool subtract) {
    for (int j = from; j < length; ++j) {
        Word b = pivot[j];
        if (subtract) std::swap(b.pos, b.neg);
        dst[j] = add(base[j], b);
    }
}
int main(int argc, char** argv) {
    if (argc != 4) return 2;
    int n = std::stoi(argv[1]), blocks = (n+63)/64, length = 2*blocks;
    std::ifstream in(argv[2], std::ios::binary);
    std::vector<Word> data(std::size_t(n)*length), table(243*length);
    std::vector<Word*> rows(n);
    std::vector<Bits> nz(blocks), minus(blocks);
    for (int i = 0; i < n; ++i) {
        rows[i] = data.data()+std::size_t(i)*length;
        in.read(reinterpret_cast<char*>(nz.data()), blocks*sizeof(Bits));
        in.read(reinterpret_cast<char*>(minus.data()), blocks*sizeof(Bits));
        if (!in) return 2;
        for (int j = 0; j < blocks; ++j) {
            if (minus[j] & ~nz[j]) return 2;
            rows[i][j] = {nz[j]^minus[j], minus[j]};
        }
        rows[i][blocks+i/64].pos = Bits(1)<<(i%64);
    }
    if (in.peek() != std::char_traits<char>::eof()) return 2;
    for (int k = 0; k < n; k += 5) {
        int width = std::min(5, n-k), from = k/64;
        for (int t = 0; t < width; ++t) {
            int col = k+t, selected = col;
            for (; selected < n; ++selected) {
                Word* row = rows[selected];
                for (int h = 0; h < t; ++h) {
                    int coeff = entry(row, k+h);
                    if (coeff) combine(row, row, rows[k+h], from, length, coeff==1);
                }
                if (entry(row, col)) break;
            }
            if (selected == n) { std::cerr << "No pivot at " << col << '\n'; return 1; }
            std::swap(rows[col], rows[selected]);
            Word* pivot = rows[col];
            if (entry(pivot,col)==2)
                for (int j = from; j < length; ++j) std::swap(pivot[j].pos, pivot[j].neg);
            for (int h = k; h < col; ++h) {
                int coeff = entry(rows[h], col);
                if (coeff) combine(rows[h], rows[h], pivot, from, length, coeff==1);
            }
        }
        int power = 1;
        for (int t = 0; t < width; ++t) {
            for (int code = 0; code < power; ++code) {
                const Word* base = table.data()+code*length;
                combine(table.data()+(code+power)*length, base, rows[k+t], from, length, true);
                combine(table.data()+(code+2*power)*length, base, rows[k+t], from, length, false);
            }
            power *= 3;
        }
        for (int i = 0; i < n; ++i) {
            if (k<=i && i<k+width) continue;
            Word* row = rows[i];
            int code = 0;
            for (int t = width-1; t >= 0; --t) code = 3*code+entry(row,k+t);
            if (!code) continue;
            const Word* change = table.data()+code*length;
            for (int j = from; j < length; ++j) row[j] = add(row[j], change[j]);
        }
        if ((k % 1000)==0) std::cout << "Pivot " << k << '/' << n << std::endl;
    }
    std::ofstream out(argv[3],std::ios::binary);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < blocks; ++j) {
            Word left = rows[i][j], right = rows[i][blocks+j];
            Bits diag = (j==i/64) ? Bits(1)<<(i%64) : 0;
            if (left.pos!=diag || left.neg || (right.pos&right.neg)) return 1;
            nz[j] = right.pos | right.neg;
            minus[j] = right.neg;
        }
        out.write(reinterpret_cast<const char*>(nz.data()), blocks*sizeof(Bits));
        out.write(reinterpret_cast<const char*>(minus.data()), blocks*sizeof(Bits));
    }
    return out ? 0 : 2;
}
