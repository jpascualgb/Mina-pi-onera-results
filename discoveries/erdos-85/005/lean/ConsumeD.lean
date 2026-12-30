import ConsumeC
namespace Mine

theorem matchingH06 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4) :
    let d := fun a => g.d a (v::(S++T))
    let m := fun a => (diff f g).d a (S++T)
    let b := fun a => (diff g f).d a (S++T)
    (∀ a ∈ S++T, m a ≤ 1 ∧ b a ≤ 1) ∧ (∀ a ∈ S, b a = 0) ∧
      (∀ a ∈ T, d a = 10 → b a = 1 ∧ m a = 0) := by
  exact matchingH05F o free low four (consumeH06F o)

end Mine
