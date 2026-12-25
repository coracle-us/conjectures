# Checks (not needed for the proof)

Python 3.10 or newer (standard library only) and a C compiler. Each command finishes in about a minute or less on a laptop.

```sh
python3 -I check_tables.py 4      # stage table, minimum degree at least 4
python3 -I check_tables.py 3      # stage table, minimum degree at least 3 (stage 3 is by hand in the paper)
python3 -I exact_small.py         # exact game values on small graphs against both theorems
cc -O2 -o simulate_degree4 simulate_degree4.c && ./simulate_degree4 100000
cc -O2 -o simulate_degree3 simulate_degree3.c && ./simulate_degree3 100000
```

Expected: every script ends without an assertion error, both simulations print `violations 0`, and the exact solver prints `no violation of either theorem`. Random tests support the proofs and do not replace them.
