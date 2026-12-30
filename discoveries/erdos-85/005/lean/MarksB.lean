import FilterH02
namespace Mine

private theorem fitH03 {α : Type} {l b : List α}
    (n : l.Nodup) (s : l ⊆ b) : l.length ≤ b.length := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp n
    have ha : a ∈ b := s (by simp)
    obtain ⟨u,w,rfl⟩ : ∃ u w : List α, b = u ++ a :: w := by
      clear s
      induction b with
      | nil => simp at ha
      | cons x b hb =>
        rcases List.mem_cons.mp ha with rfl | h
        · exact ⟨[],b,rfl⟩
        obtain ⟨u,w,rfl⟩ := hb h
        exact ⟨x::u,w,rfl⟩
    have ht : l ⊆ u ++ w := by
      intro z hz
      have ne : z ≠ a := fun e => na (e ▸ hz)
      simpa [ne] using s (List.mem_cons.mpr (.inr hz))
    have h := ih (b := u ++ w) nd ht
    simp at h ⊢ <;> omega

inductive TagH03 where
  | dst (t : Nat)
  | viaV (y : Nat)
  | lost (y a : Nat)
  | cut (b : Nat × Nat)
  | dup (b : Nat × Nat)

def billH03 (g : Graph) (U Y : V) (f : Nat → Nat → TagH03) :=
  Y.flatMap fun y => (g.N y U).map (f y)

private theorem sizeH03 (g : Graph) (U Y : V) (f : Nat → Nat → TagH03)
    (k : Nat) (h : ∀ y ∈ Y, k ≤ g.d y U) :
    k * Y.length ≤ (billH03 g U Y f).length := by
  induction Y with
  | nil => simp [billH03]
  | cons y l ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    change k * (l.length + 1) ≤
      ((g.N y U).map (f y) ++ billH03 g U l f).length
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, List.length_append, List.length_map]
    exact Nat.add_le_add (h y (by simp)) ht

private theorem pairsH03 (Y L : V) :
    (Y.flatMap fun y => L.map (TagH03.lost y)).length = Y.length * L.length := by
  induction Y with
  | nil => simp
  | cons y l ih => simp [ih, Nat.add_mul, Nat.add_comm]

-- Enlace pendiente con G,F sin C4. Y ⊆ N_A(x), e=[x∈S], L vecinos
-- perdidos, B bajas, J las de x y Q dobles con representante fijo.
-- Construir f y probar Nodup e inclusión. Se reservan los destinos
-- sin retorno y J. Cada segunda marca usa dup.
open TagH03 in
theorem marksH03 (g : Graph) (x v e : Nat) (U Y L : V)
    (B J Q : List (Nat × Nat)) (f : Nat → Nat → TagH03)
    (_hu : (x :: U).Nodup) (_ny : Y.Nodup)
    (n : U.length = 80) (b : B.length = 4) (l : L.length = J.length + e)
    (hy : Y ⊆ U) (h : ∀ y ∈ x :: U, 9 ≤ g.d y (x :: U)) :
    let C := billH03 g (x :: U) Y f ++
      billH03 g U (g.N x (x :: U)) (fun _ => dst) ++ J.map cut
    let P := U.map dst ++ (g.N v Y).map viaV ++
      (Y.flatMap fun y => L.map (lost y)) ++ B.map cut ++ Q.map dup
    C.Nodup → C ⊆ P →
      9 * Y.length + 8 * g.d x (x :: U) + J.length ≤
      80 + g.d v Y + Y.length * (J.length + e) + 4 + Q.length := by
  intro C P hn hs
  have hc := fitH03 hn hs
  have hi := sizeH03 g (x :: U) Y f 9 fun y h' =>
    h y (List.mem_cons.mpr (.inr (hy h')))
  have hp := sizeH03 g U (g.N x (x :: U)) (fun _ => dst) 8 (by
    intro a ha
    obtain ⟨hu,he⟩ := g.mem.mp ha
    have h9 := h a hu
    simp [Graph.d, Graph.N, g.sym he] at h9 ⊢ <;> omega)
  simp only [C,P,List.length_append,List.length_map,pairsH03,n,b,l] at hc
  unfold Graph.d
  omega
end Mine
