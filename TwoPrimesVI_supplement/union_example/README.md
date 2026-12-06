# union_example: finite check for the example in which the room of a union enters the dimension

TwoPrimesVI, Section "When the rooms of unions enter": six bases in three pairs
A1 = {2*5^4*7^2, 3*5^4*7^2}, A2 = {2*5^4*11^2, 3*5^4*11^2}, A3 = {2*13^4, 3*13^4}, ratio R = 1.2.
`check_example.py` prints lambda of the pairs and of their unions, delta = l1 + l2 - l12 - R and omega = l12 + l3 - R, and
E_R of all 203 partitions of the six bases: the three pairs are the only partition with the largest value (floating
point; the gap to the next one is delta = 0.0928). Output: `output.txt`. Python 3, standard library only.
This is a finite computation and no part of a proof of the statement in the article.
