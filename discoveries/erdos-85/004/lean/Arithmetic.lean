import Pairs3
namespace Mine
theorem zeroCap (c Z : Nat) (lo : 2 ≤ c) (hi : c ≤ 4)
 (count : (9-c)*(c-1) ≤ Z) (cap : Z ≤ 11) : c = 2 ∧ 7 ≤ Z := by
 have cases : c = 2 ∨ c = 3 ∨ c = 4 := by omega
 rcases cases with h|h|h <;> subst c <;> omega
#print axioms Mine.zeroCap
end Mine
