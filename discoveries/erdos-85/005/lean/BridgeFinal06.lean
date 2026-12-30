import GraphInputs06
import ChargeParity06
import B06Arithmetic

namespace Mine
open Graph
set_option maxHeartbeats 3200000

private theorem newIncidences (g f : Graph) (S L : V)
    (old : ∀ x ∈ L, g.d x S ≤ 1) :
    (dbl85 f S L).length ≤ (diff f g).E L S := by
  have cost := (diff f g).lower (A := dbl85 f S L) (B := S) (r := 1) (by
    intro x hx
    obtain ⟨hl, ht⟩ := List.mem_filter.mp hx
    have two : f.d x S = 2 := by simpa using ht
    have h := old x hl
    have balance := bal g f x S
    omega)
  have split := part (diff f g) L S (fun x => f.d x S == 2)
  unfold dbl85 at cost ⊢
  omega

theorem threeInputs06 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ x ∈ S ++ T, 9 ≤ f.d x (S ++ T))
    (d3 : edges (diff g f) (S ++ T) = 3) :
    (dbl85 f S S).length ≤ 2 * edges (diff f g) S ∧
    edges (diff f g) S ≤ 3 ∧
    2 * edges (diff f g) S + (dbl85 f S T).length ≤ 9 + (diff g f).E S T := by
  have s : Source g S T 7 := sourceOf (m := 7) o
  have r : Target f S T 7 := ⟨free, low⟩
  have inside := newIncidences g f S S (fun x hx => g.one s.ns (s.mat x hx))
  have outside := newIncidences g f S T (fun x hx => s.ext x hx)
  rw [(diff f g).flip T S] at outside
  have pair := twice (diff f g) S
  have limit : q g S T 7 ≤ 9 := by
    rw [← o.degree]
    exact List.length_filter_le _ _
  have total := s.totalChargeThree r (show edges (diff g f) (S ++ T) ≤ 3 by omega)
  have residual := residualThree o free low d3
  have deleted := twice (diff g f) S
  have none : (diff g f).E S S = 0 := by omega
  have balance := s.bs r
  exact ⟨by omega, by omega, by omega⟩

theorem twoCases06 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ x ∈ S ++ T, 9 ≤ f.d x (S ++ T))
    (d3 : edges (diff g f) (S ++ T) = 3) :
    let b := (diff g f).E S T
    let e := (zeros85 f S (S ++ T)).length - 7
    let i := (zeros85 f S S).length
    let u := (zeros85 f S T).length
    let j := (dbl85 f S S).length
    let r := (dbl85 f S T).length
    let a := edges (diff f g) S
    let c := cross85 f (dbl85 f S S) (dbl85 f S T) T
    let h := f.E (zeros85 f S T) (dbl85 f S T)
    let n := cross85 f (rest02 f S) (dbl85 f S T) S
    (b, r, a, n, u, h) = (1, 4, 3, 0, 8, 8) ∧ c = 4*e ∧
    ((e = 1 ∧ j = 5 ∧ i = 0) ∨ (e = 2 ∧ j = 6 ∧ i = 1)) := by
  intro b e i u j r a c h n
  obtain ⟨hj2, ha, hab⟩ := threeInputs06 o free low d3
  obtain ⟨_, excluded, cap, paths⟩ := graphInputs06 o free low d3
  obtain ⟨hb, he, hj, hu, oddSum, hr, charge, parity⟩ := chargeParity06 o free low d3
  exact b06Arithmetic b e i u j r a c h n hb he hj hu oddSum hj2 ha hab hr
    charge cap paths parity excluded
end Mine
#print axioms Mine.threeInputs06
#print axioms Mine.twoCases06
