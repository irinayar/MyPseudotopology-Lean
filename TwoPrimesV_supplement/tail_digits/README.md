# Marks near the end of a common-grid number

- `tail_check.py` (Python 3; `python -I tail_check.py`): (1) tests, on signed and usual base-p expansions of
  integers divisible by a high power of a prime divisor r of p, the gap inequality k_(t+1) <= tau (k_t + 1),
  tau = log p / (v_r(p) log r), as long as (k_t + 1) log p < v_r(B) log r; (2) counts the non-zero digits in the
  bases 6 and 10 of some numbers a / 2^h.
- `tail_check.txt`: the output of one run (random seed fixed).

Finite tests; they are no part of a proof.

- `audit_check.py` (Python 3; `python -I audit_check.py`; written in an independent audit): (1) checks exactly the
  inequalities of the chain lemma on all signed expansions with four places in the bases 2 to 7, for every prime
  divisor of the base; (2) checks exactly, for all words of five digits in the bases 2 to 7, the formulas for the
  integer `(p-1) p^m T`, and for `p^m T` with non-zero digits, and that `m` is the least exponent.
- `audit_check.txt`: its output.

Finite tests too; they are no part of a proof.
