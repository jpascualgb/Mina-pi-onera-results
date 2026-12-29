import Case03
namespace Mine
open Graph

theorem graphInputs06 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ x ∈ S ++ T, 9 ≤ f.d x (S ++ T))
    (d3 : edges (diff g f) (S ++ T) = 3) :
    let Z := (zeros85 f S (S ++ T)).length
    let P := dbl85 f S S
    let Q := dbl85 f S T
    let X := rest02 f S
    let U := zeros85 f S T
    let C := cross85 f P Q T
    let n := cross85 f X Q S
    let H := f.E U Q
    7 ≤ Z ∧ (Z - 7 ≠ 0 ∨ P.length ≠ 3) ∧
      C ≤ Q.length * (Z - 7) ∧
      Q.length * P.length + n ≤ 2 * Q.length + H + C := by
  intro Z P Q X U C n H
  have lower : 7 ≤ Z := (residualZeros o free low d3).2.2.1
  refine ⟨lower, ?_, ?_, ?_⟩
  · by_cases eq : Z = 7
    · exact Or.inr (case03 o free low d3 eq)
    · exact Or.inl (by omega)
  · have s : Source g S T 7 := sourceOf (m := 7) o
    have t : Target f S T 7 := ⟨free, low⟩
    exact Nat.le_trans (Nat.le_add_left _ _) (combined85 s t).2
  · have bound : 7 * Q.length + f.E Q Q + n ≤ Q.length * X.length + C + H :=
      paths02 o free low d3
    have split : P.length + X.length = 9 := (size02 f S).symm.trans o.degree
    have mass := congrArg (fun k : Nat => Q.length * k) split
    change Q.length * (P.length + X.length) = Q.length * 9 at mass
    rw [Nat.mul_add] at mass
    omega
end Mine
#print axioms Mine.graphInputs06
