"""Departure of the model distribution function from the closed form just above x0 = sqrt(ln 2).  With t = x^2/ln 2 = 1 + tau, the model gives F = 1 - G_infty(t) = 3t/pi^2 - E(t),
E(t) = (6/pi^2) Int_{beta + delta > 1, beta, delta <= 1, beta delta > 1/t} (t - 1/(beta delta)) d beta d delta  (the contribution of the corner (1,1)).  Near the corner (u = 1 - beta, v = 1 - delta)
the region is u + v < tau + O(tau^2) and the integrand is tau - (u + v) + O(tau^2), so E = tau^3/pi^2 + O(tau^4).  This program evaluates E from the accurate quadrature of amin_scaling_limit_gl.py
(in the same folder) and prints E, E / (tau^3/pi^2) and (E - tau^3/pi^2)/tau^4 (which tends to -5/(4 pi^2) = -0.12665).  Usage: python -I amin_model_cubic.py"""
import math, sys
sys.path.insert(0, ".")
from amin_scaling_limit_gl import G
print("-5/(4 pi^2) = %.5f" % (-5 / (4 * math.pi ** 2)))
for tau in (0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.4):
    t = 1 + tau
    E = 3 * t / math.pi ** 2 - (1 - G(t))
    print("tau = %.3f  E = %.4e  E/(tau^3/pi^2) = %.4f  (E - tau^3/pi^2)/tau^4 = %.4f" % (tau, E, E / (tau ** 3 / math.pi ** 2), (E - tau ** 3 / math.pi ** 2) / tau ** 4))
