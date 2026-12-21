import Mathlib

/-!
# Three primitive square progressions through one marked square

The parameters p and q satisfy p² - 2q² = 1.  Twice each Gaussian
coordinate is used to keep all identities integral.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquareRoles

def v (p q : ℤ) : ℤ := 17*p + 3*q
def l (p q : ℤ) : ℤ := 3*p + 34*q

def a (p q : ℤ) : ℤ := 20*p + v p q
def b (p q : ℤ) : ℤ := p*v p q + 10
def c (p q : ℤ) : ℤ := 2*q*(l p q + 13) - (l p q - 13)
def d (p q : ℤ) : ℤ := 2*q*(l p q - 13) + (l p q + 13)
def e (p q : ℤ) : ℤ := 20*p - v p q
def f (p q : ℤ) : ℤ := p*v p q - 10

def anchor (p q : ℤ) : ℤ := (2*p^2 - 1)*(v p q ^ 2 - 200)
def rise (p q : ℤ) : ℤ :=
  4*a p q*b p q*(a p q + b p q)*(a p q + 2*b p q)
def mid4 (p q : ℤ) : ℤ :=
  c p q*d p q*(d p q - c p q)*(d p q + c p q)
def fall (p q : ℤ) : ℤ :=
  4*e p q*f p q*(e p q - f p q)*(e p q - 2*f p q)

end SquareRoles
