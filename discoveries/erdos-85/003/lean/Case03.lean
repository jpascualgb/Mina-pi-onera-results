import Paths02
import BoundP
namespace Mine
open Graph
set_option maxHeartbeats 2400000
variable {g f : Graph} {S T : V} {v : Nat}

theorem cover03 (s : Source g S T 7) (r : Target f S T 7)
    (none : (diff g f).E S S = 0) (nt : (diff g f).E S T = 0)
    (nozero : (zeros85 f S S).length = 0) :
    let Q := dbl85 f S T
    let P := dbl85 f S S
    let X := rest02 f S
    Q.length ≤ cross85 f X Q S + P.length := by
  intro Q P X
  have lb := (diff f g).lower (A:=Q) (B:=S) (r:=1) (by
    intro x hx
    obtain ⟨xt,h⟩ := List.mem_filter.mp hx
    have two : f.d x S = 2 := by simpa using h
    have := s.ext x xt
    have := bal g f x S
    omega)
  rw [(diff f g).flip] at lb
  have ub := g.upper (A:=P) (B:=S) (by
    intro x hx
    exact g.one s.ns (s.mat x (List.mem_filter.mp hx).1))
  rw [g.flip] at ub
  have cost (y : Nat) (ys : y ∈ S) :
      (diff f g).d y Q ≤ f.d y Q * f.d y X + g.d y P := by
    have e := point04 (diff g f) ys S
    have t := point04 (diff g f) ys T
    have a := s.inside y ys
    have b := s.freg r (show y ∈ S++T by simp [ys])
    rw [g.add] at a
    rw [f.add] at b
    have bs := bal g f y S
    have bt := bal g f y T
    have small : (diff f g).d y Q ≤ (diff f g).d y T :=
      sub04 _ (s.nt.filter _) (fun _ h => (List.mem_filter.mp h).1)
    by_cases h : (diff f g).d y Q = 0
    · omega
    have old : g.d y S ≥ 1 := by
      by_cases z : f.d y S = 0
      · have memz : y ∈ zeros85 f S S := by simp [zeros85,ys,z]
        have := List.length_pos_of_mem memz
        omega
      omega
    have split : g.d y S = g.d y P + g.d y X := split02 g f S y
    by_cases gx : g.d y X = 0
    · omega
    have bx : (diff g f).d y X ≤ (diff g f).d y S :=
      sub04 _ (s.ns.filter _) (fun _ u => (List.mem_filter.mp u).1)
    have fx := bal g f y X
    have bq : (diff g f).d y Q ≤ (diff g f).d y T :=
      sub04 _ (s.nt.filter _) (fun _ u => (List.mem_filter.mp u).1)
    have fq := bal g f y Q
    have := Nat.mul_pos (show 0 < f.d y Q by omega) (show 0 < f.d y X by omega)
    omega
  have total (Y : V) (sub : Y ⊆ S) : (diff f g).E Y Q ≤ cross85 f X Q Y + g.E Y P := by
    induction Y with
    | nil => simp [E]
    | cons y Y ih =>
      have t := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      have a := cost y (sub (by simp))
      simp only [E,cross85,List.map_cons,List.sum_cons] at t ⊢
      omega
  have := total S (fun _ h => h)
  omega

theorem case03 (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T))
    (d3 : edges (diff g f) (S++T) = 3)
    (z7 : (zeros85 f S (S++T)).length = 7)
    (p3 : (dbl85 f S S).length = 3) : False := by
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
  have q5 : 5 ≤ (dbl85 f S T).length := by
    have u := mass (S++T) (fun _ h => h)
    have w := f.lower (A:=S) (B:=S++T) (r:=9) (by
      intro x hx
      exact low x (by simp [hx]))
    rw [f.flip] at w
    have sz := o.size
    rw [List.length_cons] at sz
    have := o.degree
    rw [show dbl85 f S (S++T) = dbl85 f S S ++ dbl85 f S T by simp [dbl85,List.filter_append],
      List.length_append (as:=dbl85 f S S)] at u
    omega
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
  have no : (diff g f).E S T = 0 ∧ (diff g f).E S S = 0 := by
    have ev := twice (diff g f) S
    unfold Q dbl85 at spent
    unfold dbl85 at q5
    omega
  have zero : (zeros85 f S S).length = 0 := by
    have p := budgetP04 o free low d3
    dsimp only at p
    rw [p3,z7,no.1] at p
    omega
  have n := cover03 s r no.2 no.1 zero
  have w := paths02 o free low d3
  have k := combined85 s r
  dsimp only at n w k
  have odd := chargeGraph85 f _ _ k.1
  have u7 : (zeros85 f S T).length = 7 := by
    rw [show zeros85 f S (S++T) = zeros85 f S S ++ zeros85 f S T by simp [zeros85,List.filter_append],
      List.length_append] at z7
    omega
  have x6 : (rest02 f S).length = 6 := by
    have := size02 f S
    have := o.degree
    omega
  rw [x6] at w
  have k2 := k.2
  rw [z7,Nat.sub_self,Nat.mul_zero] at k2
  omega
#print axioms case03
end Mine
