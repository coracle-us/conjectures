# Programs

C++17, no dependencies. All decisions use integers and bit sets.

| File | Purpose |
|---|---|
| `generate.cpp` | Lists the simple 3-connected planar graphs with maximum degree ≤ D and cp ≤ K |
| `check.cpp` | Separately written. Verifies that such a list is complete and that every graph in it has a feedback vertex set of size ≤ 2K |
| `second_enumeration.cpp` | Second, separately written enumeration; it also tests small planar multigraphs directly |
| `polyhedra_cp2.cpp` | Test of Theorem 2 with no degree bound (not used in any proof) |

## Theorem 4

    c++ -O3 -std=c++17 generate.cpp -o generate
    c++ -O3 -std=c++17 check.cpp -o check
    ./generate 3 4 96 k3.txt
    ./check 3 4 k3.txt

The first run takes up to an hour and several GB of memory. `k3.txt` has about 309 MB and is not included. The check can be split: `./check 3 4 k3.txt r 8` for r = 0, …, 7 covers the list in eight parts. For a quick trial replace `3 4` by `2 4` (541 graphs, about a second).

    c++ -O3 -std=c++17 second_enumeration.cpp -o second
    ./second poly 4 3 0

## Test of Theorem 2

    c++ -O3 -std=c++17 polyhedra_cp2.cpp -o polyhedra
    ./polyhedra 2 28

The outputs are in `outputs/`.
