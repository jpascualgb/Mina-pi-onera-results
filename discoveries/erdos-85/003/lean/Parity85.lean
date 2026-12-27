import Zeros
namespace Mine
open Graph

theorem oddCharge85 (U : List Nat) (q d : Nat → Nat)
    (dom : ∀ x ∈ U, q x ≤ d x)
    (even : 2 ∣ (U.map d).sum) :
    2 * (U.map q).sum + (U.map q).sum % 2 ≤
      2 * U.length + (U.map (fun x => q x * (d x - 1))).sum := by
  have step (a b : Nat) (h : a ≤ b) :
      2*a < 2 + a*(b-1) ∨ (2*a = 2 + a*(b-1) ∧ a = b) := by
    by_cases hb : 3 ≤ b
    · have hm := Nat.mul_le_mul_left a (show 2 ≤ b-1 by omega)
      omega
    · have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha with rfl | rfl | rfl <;> omega
  have aux (L : List Nat) (h : ∀ x ∈ L, q x ≤ d x) :
      2 * (L.map q).sum < 2 * L.length +
          (L.map (fun x => q x * (d x - 1))).sum ∨
      (2 * (L.map q).sum = 2 * L.length +
          (L.map (fun x => q x * (d x - 1))).sum ∧
       (L.map q).sum = (L.map d).sum) := by
    induction L with
    | nil => simp
    | cons x L ih =>
      have hx := step (q x) (d x) (h x (by simp))
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  rcases aux U dom with hlt | ⟨heq, hs⟩
  · have hm := Nat.mod_lt (U.map q).sum (show 0 < 2 by decide)
    omega
  · have hev : 2 ∣ (U.map q).sum := by
      rw [hs]
      exact even
    rw [Nat.mod_eq_zero_of_dvd hev, Nat.add_zero]
    omega

def charge85 (f : Graph) (U Q : V) :=
  (U.map (fun y => f.d y Q * (f.d y U - 1))).sum

theorem chargeGraph85 (f : Graph) (U Q : V)
    (dom : ∀ y ∈ U, f.d y Q ≤ f.d y U) :
    2 * f.E U Q + f.E U Q % 2 ≤ 2 * U.length + charge85 f U Q := by
  exact oddCharge85 U (fun y => f.d y Q) (fun y => f.d y U) dom
    ⟨edges f U, twice f U⟩

theorem saturation85 (f : Graph) (U Q : V) (C e : Nat)
    (dom : ∀ y ∈ U, f.d y Q ≤ f.d y U)
    (budget : charge85 f U Q + C ≤ Q.length * e)
    (tight : 2 * f.E U Q + C = 2 * U.length + Q.length * e) :
    2 ∣ f.E U Q := by
  have bound := chargeGraph85 f U Q dom
  omega
#print axioms Mine.saturation85
end Mine
