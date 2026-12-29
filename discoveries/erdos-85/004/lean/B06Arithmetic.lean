import Std

namespace Mine
set_option maxHeartbeats 4000000 in
theorem b06Arithmetic (b e i u j r a c h n : Nat)
    (hb : b ≤ 1) (he : e ≤ b + 1)
    (hj : j + r = 8 + e) (hu : i + u = 7 + e)
    (oddSum : (i + j) % 2 = 1)
    (hj2 : j ≤ 2*a) (ha : a ≤ 3) (hab : 2*a + r ≤ 9 + b)
    (hr : r + 2*b ≤ 6)
    (charge : b = 1 ∨ i = 0 ∨ (e = 1 ∧ c ≤ 1))
    (cap : c ≤ r*e) (paths : r*j + n ≤ 2*r + h + c)
    (parity : 2*h + c < 2*u + r*e ∨ (2*h + c = 2*u + r*e ∧ h%2 = 0))
    (excluded : e ≠ 0 ∨ j ≠ 3) :
    (b, r, a, n, u, h) = (1, 4, 3, 0, 8, 8) ∧ c = 4*e ∧
    ((e = 1 ∧ j = 5 ∧ i = 0) ∨ (e = 2 ∧ j = 6 ∧ i = 1)) := by
  simp only [Prod.mk.injEq]
  have small : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  have size : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases small with rfl | rfl | rfl <;>
    rcases size with rfl | rfl | rfl | rfl | rfl <;> omega
end Mine

