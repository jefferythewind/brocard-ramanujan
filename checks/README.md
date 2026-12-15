# Independent finite checks

These two optional programs test every index from 1 through 1,000,000. The first uses a table of square residues. The second uses Euler’s criterion with different primes. Neither program supplies the large-index bound or the Lean certificate.

Run from this directory with Python 3.9 or later and a C++17 compiler.

```bash
python3 -I brocard_check.py > python-replay.log
diff -u python.log python-replay.log
g++ -std=c++17 -O3 euler_check.cpp -o euler_check
./euler_check > euler-replay.log
diff -u euler.log euler-replay.log
```
