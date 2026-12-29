import Case03
namespace Mine
open Graph
set_option maxHeartbeats 3200000
private theorem smallCharge (j i c z : Nat) (hj : 2 ≤ j) (hi : 1 ≤ i)
    (lo : 7 ≤ z) (up : z ≤ 8)
    (b : (c : Int) ≤ (j : Int) * ((z : Int) - 7) - (i : Int) * ((j : Int) - 1 - (0 : Int))) :
    z - 7 = 1 ∧ c ≤ 1 := by
  have lower := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (i : Int) by omega)
    (show (0 : Int) ≤ (j : Int) - 1 - 0 by omega)
  rw [Int.one_mul] at lower
  rcases (show z = 7 ∨ z = 8 by omega) with hz | hz
  · rw [show (z : Int) - 7 = 0 by omega, Int.mul_zero] at b
    omega
  · rw [show (z : Int) - 7 = 1 by omega, Int.mul_one] at b
    omega

theorem chargeParity06 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T))
    (d3 : edges (diff g f) (S++T) = 3) :
    let b := (diff g f).E S T
    let e := (zeros85 f S (S++T)).length - 7
    let i := (zeros85 f S S).length
    let u := (zeros85 f S T).length
    let j := (dbl85 f S S).length
    let q := (dbl85 f S T).length
    let c := cross85 f (dbl85 f S S) (dbl85 f S T) T
    let h := f.E (zeros85 f S T) (dbl85 f S T)
    b ≤ 1 ∧ e ≤ b+1 ∧ j+q = 8+e ∧ i+u = 7+e ∧ (i+j)%2 = 1 ∧ q+2*b ≤ 6 ∧
    (b = 1 ∨ i = 0 ∨ (e = 1 ∧ c ≤ 1)) ∧
    (2*h+c < 2*u+q*e ∨ (2*h+c = 2*u+q*e ∧ h%2 = 0)) := by
  dsimp only
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  let Q := dbl85 f S T
  have cap := (residualZeros o free low d3).1
  have mass (L : V) (sub : L ⊆ S++T) :
      f.E L S + (zeros85 f S L).length = L.length + (dbl85 f S L).length := by
    induction L with
    | nil => simp [E,zeros85,dbl85]
    | cons y Y ih =>
      have h := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      have a := cap y (sub (by simp))
      by_cases e : f.d y S = 0 <;> by_cases b : f.d y S = 2 <;>
        simp [E,zeros85,dbl85,e,b] at h ⊢ <;> omega

  have spent := (diff g f).lower (A:=Q) (B:=T) (r:=1) (by
    intro x hx
    obtain ⟨xt,h⟩ := List.mem_filter.mp hx
    have two : f.d x S = 2 := by simpa using h
    have a := s.low x xt
    have b := s.freg r (show x ∈ S++T by simp [xt])
    rw [g.add] at a
    rw [f.add] at b
    have := s.ext x xt
    have := bal g f x T
    omega)
  have partT := part (diff g f) T T (fun y => f.d y S == 2)
  have total := twice (diff g f) (S++T)
  rw [joinE] at total

  have hr : (dbl85 f S T).length + 2*(diff g f).E S T ≤ 6 := by
    unfold Q dbl85 at spent
    unfold dbl85
    omega
  obtain ⟨_,_,lo,up,hb⟩ := residualZeros o free low d3
  have sz := o.size
  rw [List.length_cons] at sz
  have deg := o.degree
  have hu : (zeros85 f S S).length + (zeros85 f S T).length =
      (zeros85 f S (S++T)).length := by simp [zeros85,List.filter_append]
  have sum (L : V) (sub : L ⊆ S) : f.E L (S++T) = 9*L.length := by
    induction L with
    | nil => simp [E]
    | cons x xs ih =>
      have tail := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      have xs0 := sub (show x ∈ x::xs by simp)
      have hd := s.freg r (show x ∈ S++T by simp [xs0])
      simp only [E,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
      omega
  have all := mass (S++T) (fun _ hx => hx)
  rw [show dbl85 f S (S++T) = dbl85 f S S ++ dbl85 f S T by simp [dbl85,List.filter_append],
      List.length_append (as:=dbl85 f S S)] at all
  have tot := sum S (fun _ hx => hx)
  rw [f.flip] at tot
  have hj : (dbl85 f S S).length + (dbl85 f S T).length =
      8 + ((zeros85 f S (S++T)).length - 7) := by omega
  have odd := mass S (fun _ hx => List.mem_append.mpr (.inl hx))
  have even := twice f S
  refine ⟨hb,by omega,hj,by omega,by omega,hr,?_,?_⟩
  · by_cases eq : (diff g f).E S T = 1
    · exact Or.inl eq
    by_cases zero : (zeros85 f S S).length = 0
    · exact Or.inr (Or.inl zero)
    have bound := budgetP04 o free low d3
    dsimp only at bound
    rw [show (diff g f).E S T = 0 by omega] at bound
    exact Or.inr (Or.inr (smallCharge _ _ _ _ (by omega) (by omega) lo (by omega) bound))
  · have k := combined85 s r
    dsimp only at k
    have ch := chargeGraph85 f _ _ k.1
    have kc := k.2
    omega
end Mine
#print axioms Mine.chargeParity06
