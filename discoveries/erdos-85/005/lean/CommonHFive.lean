import BridgeL
import Row
import Cover
namespace Mine

abbrev ZH05 (g f : Graph) (W : V) (x : Nat) :=
  (g.N x W).filter (f.e x)
abbrev linksH05 (g f : Graph) (W : V) (x y z : Nat) :=
  (ZH05 g f W x).filter (fun a => (g.e y a && f.e y a) || (g.e z a && f.e z a))
def doubleH05 (g f : Graph) (W : V) (x y z : Nat) (b : Nat × Nat) : Prop :=
  b.1 ∈ W ∧ b.2 ∈ W ∧ b.1 < b.2 ∧ b.1 ≠ x ∧ b.2 ≠ x ∧
  (diff g f).e b.1 b.2 ∧ pairMarkH04T2 g f x y z b.1 b.2 ∧
  pairMarkH04T2 g f x y z b.2 b.1
abbrev exactQH05 (g f : Graph) (W : V) (x y z : Nat) (Q : List (Nat × Nat)) :=
  Q.Nodup ∧ ∀ b, b ∈ Q ↔ doubleH05 g f W x y z b

theorem orderedH05 {g f : Graph} {W : V} {x y z : Nat} {b : Nat × Nat}
    (h : doubleH05 g f W x y z b) : b.1 < b.2 := h.2.2.1
end Mine
