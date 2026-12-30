import Four07
import BridgeEightD
import BridgeEightT
import BridgeEightY
namespace Mine
open Graph
theorem fiveDeletions {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ x ∈ S ++ T, 9 ≤ f.d x (S ++ T)) :
    5 ≤ edges (diff g f) (S ++ T) := by
  have min4 := fourDeletions o free low
  by_cases four : edges (diff g f) (S ++ T) = 4
  · obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
    obtain ⟨_,_,branches⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
    exfalso
    rcases branches with eight|nine
    · by_cases emp : doublesH03 f S S = []
      · exact excludeEmptyEight o free low four eight emp
      · exact excludeLastH08 o free low four eight emp
    · exact excludeNineH08 o free low four nine
  · omega
end Mine
