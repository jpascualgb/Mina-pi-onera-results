import BridgeEightI
import Cover

namespace Mine
open Graph

private theorem atMostEnds (g : Graph) {x a b : Nat} {U : V}
    (h : g.d x U ≤ 1) (ha : a ∈ U) (hb : b ∈ U)
    (ea : g.e x a) (eb : g.e x b) : a = b := by
  have i := g.mem.mpr ⟨ha,ea⟩
  have j := g.mem.mpr ⟨hb,eb⟩
  unfold Graph.d at h
  generalize g.N x U = l at h i j
  cases l with
  | nil => cases i
  | cons y l =>
    cases l with
    | nil => simp at i j; exact i.trans j.symm
    | cons => simp only [List.length_cons] at h; omega


set_option maxHeartbeats 3200000 in
theorem sevenEndsH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (seven : (doublesH03 f S T).length = 7) :
    let A := doublesH03 f S T
    (∀ a ∈ T, ∀ b ∈ T, f.e a b → g.e a b) ∧
    ∀ a0 : Nat, ∃ y ∈ A, ∃ z ∈ A, y ≠ a0 ∧ z ≠ a0 ∧ g.e y z ∧ ¬f.e y z := by
  intro A
  classical
  let U := S++T
  let M := diff f g
  let B := diff g f
  let D := (arcs B U U).map Prod.fst
  have src : Source g S T 7 := sourceOf (m:=7) o
  have tgt : Target f S T 7 := ⟨free,low⟩
  have nd : A.Nodup := src.nt.filter _
  obtain ⟨bd,_,_⟩ := matchingH06 o free low four
  have tw {a : Nat} (h : a ∈ T) : a ∈ U := List.mem_append.mpr (.inr h)
  have size : D.length = 8 := by
    unfold D
    rw [List.length_map,arcLen,twice]
    change 2 * edges (diff g f) (S++T) = 8
    rw [four] <;> decide
  have endmem {a b : Nat} (ha : a ∈ U) (hb : b ∈ U) (e : B.e a b) : a ∈ D :=
    List.mem_map.mpr ⟨(a,b),arcMem.mpr ⟨ha,hb,e⟩,rfl⟩
  have pay {a : Nat} (ha : a ∈ T) (p : 0 < M.d a U) : a ∈ D := by
    have reg : f.d a (S++T) = 9 := src.freg tgt (tw ha)
    have big : 9 ≤ g.d a (S++T) := src.low a ha
    have eq := bal g f a (S++T)
    have pos : 0 < B.d a U := by
      change 0 < (diff f g).d a (S++T) at p
      change 0 < (diff g f).d a (S++T)
      omega
    obtain ⟨b,hb,e⟩ := B.get pos
    exact endmem (tw ha) hb e
  have gain {a : Nat} (ha : a ∈ A) : ∃ i ∈ S, M.e a i := by
    obtain ⟨at0,two⟩ := List.mem_filter.mp ha
    have ext := src.ext a at0
    have eq := bal g f a S
    have d2 : f.d a S = 2 := eq_of_beq two
    apply M.get
    change 0 < (diff f g).d a S
    omega
  have sub : A ⊆ D := by
    intro a ha
    obtain ⟨i,hi,e⟩ := gain ha
    exact pay (List.mem_filter.mp ha).1 (M.pos (show i ∈ U from List.mem_append.mpr (.inl hi)) e)
  constructor
  · intro a ha b hb ab
    apply Classical.byContradiction
    intro no
    have e : M.e a b := de.mpr ⟨ab,no⟩
    have outside {x y : Nat} (hx : x ∈ T) (hy : y ∈ T) (l : M.e x y) : x ∉ A := by
      intro h
      obtain ⟨i,hi,xi⟩ := gain h
      have eq := atMostEnds M (bd x (tw hx)).1 (List.mem_append.mpr (.inl hi)) (tw hy) xi l
      exact src.sep hi (eq.symm ▸ hy)
    exact f.ne ab (oneOutsideH04T4 A D nd seven size sub (pay ha (M.pos (tw hb) e))
      (pay hb (M.pos (tw ha) (M.sym e))) (outside ha hb e) (outside hb ha (M.sym e)))
  · intro a0
    have total (a : Nat) (ha : a ∈ D) : ∃ b ∈ U, a ∈ U ∧ B.e a b := by
      obtain ⟨⟨x,b⟩,h,hx0⟩ := List.mem_map.mp ha
      change x = a at hx0
      subst x
      obtain ⟨hx,hb,e⟩ := arcMem.mp h
      exact ⟨b,hb,hx,e⟩
    let mate (a : Nat) := if h : a ∈ D then Classical.choose (total a h) else a
    have spec (a : Nat) (ha : a ∈ D) : mate a ∈ U ∧ a ∈ U ∧ B.e a (mate a) := by
      unfold mate
      rw [dite_eq_left ha]
      exact Classical.choose_spec (total a ha)
    have ends (a : Nat) (ha : a ∈ A) : mate a ∈ D := by
      obtain ⟨hb,hu,e⟩ := spec a (sub ha)
      exact endmem hb hu (B.sym e)
    have inv (a : Nat) (ha : a ∈ A) : mate (mate a) = a := by
      obtain ⟨hb,hu,e⟩ := spec a (sub ha)
      obtain ⟨hc,_,l⟩ := spec (mate a) (ends a ha)
      exact atMostEnds B (bd (mate a) hb).2 hc hu l (B.sym e)
    obtain ⟨y,hy,hz,ny,nz⟩ := choosePairH04T4 A D mate a0 nd seven size sub ends inv
    exact ⟨y,hy,mate y,hz,ny,nz,de.mp (spec y (sub hy)).2.2⟩
end Mine
