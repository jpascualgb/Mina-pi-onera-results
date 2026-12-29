import Endpoint07
namespace Mine
open Graph
set_option maxHeartbeats 8000000
variable {g f : Graph} {S T : V} {x y : Nat}

theorem large07 (s : Source g S T 7) (hx : x ∈ S) (hy : y ∈ T)
    (xy : g.e x y) (high : 9 ≤ g.d y T)
    (extra : ∃ z ∈ g.N y T, g.d z S = 0) : g.d x T ≤ 7 := by
  let W := S ++ T
  have yw : y ∈ W := List.mem_append.mpr (.inr hy)
  have once : g.E (T.erase y) (g.N y W) ≤ (T.erase y).length := by
    apply g.upper
    intro i hi
    obtain ⟨iny,it⟩ := s.nt.mem_erase_iff.mp hi
    apply g.one (g.nd s.nd y)
    intro a ha b hb ia ib
    obtain ⟨aw,ya⟩ := g.mem.mp ha
    obtain ⟨bw,yb⟩ := g.mem.mp hb
    exact s.free i (List.mem_append.mpr (.inr it)) y yw iny a aw b bw ia ya ib yb
  have whole : g.E (g.N y W) T ≤ 71 + g.d y T := by
    have perm := smperm (List.perm_cons_erase hy) (fun i => g.d i (g.N y W))
    change g.E T (g.N y W) = g.d y (g.N y W) + g.E (T.erase y) (g.N y W) at perm
    have cap : g.d y (g.N y W) ≤ g.d y W := by
      exact (g.nd (g.nd s.nd y) y).length_le_of_subset
        (fun _ hi => (g.mem.mp hi).1)
    have deg : g.d y W = g.d y S + g.d y T := g.add y S T
    have sz := s.toFrame.sizeT
    have ext := s.ext y hy
    rw [List.length_erase_of_mem hy] at once
    rw [g.flip]
    omega
  obtain ⟨z,hz,zero⟩ := extra
  have lower : 8*g.d y T < g.E (g.N y T) T := by
    apply extra07 (w:=fun i => g.d i T) (a:=z) hz
    · intro i hi
      have it := (g.mem.mp hi).1
      have l := s.low i it
      rw [g.add] at l
      have := s.ext i it
      omega
    · have l := s.low z (g.mem.mp hz).1
      rw [g.add] at l
      omega
  have sub : g.d x T ≤ g.E (g.N y S) T := point07 g (g.mem.mpr ⟨hx,g.sym xy⟩)
  have split : g.N y W = g.N y S ++ g.N y T := by simp [N,W,List.filter_append]
  rw [split,ea] at whole
  omega

theorem cover07 (f : Graph) (U Q : V) (dom : ∀ i ∈ U, f.d i Q ≤ f.d i U)
    (ch : charge85 f U Q = 0) (full : f.E U Q = U.length)
    (hy : y ∈ U) : 0 < f.d y U := by
  have one (i : Nat) (hi : i ∈ U) : f.d i Q ≤ 1 := by
    have b := smSub (A:=[i]) (B:=U) (by simp)
      (by intro j hj; simp at hj; subst j; exact hi)
      (fun z => f.d z Q * (f.d z U - 1))
    change sm U (fun z => f.d z Q * (f.d z U - 1)) = 0 at ch
    rw [ch] at b
    have eq : f.d i Q * (f.d i U - 1) = 0 := by simpa [sm] using b
    have := dom i hi
    rcases Nat.mul_eq_zero.mp eq with h|h <;> omega
  have l := smSplit (A:=[y]) (B:=U) (by simp)
    (by intro i hi; simp at hi; subst i; exact hy) (fun i => f.d i Q) one
  change f.E U Q + [y].length ≤ U.length + f.E [y] Q at l
  rw [full] at l
  simp [E] at l
  have := dom y hy
  omega

theorem fourDeletions {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ x ∈ S ++ T, 9 ≤ f.d x (S ++ T)) :
    4 ≤ edges (diff g f) (S ++ T) := by
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  have l := threeDeletions o free low
  apply Classical.byContradiction
  intro neg
  have d3 : edges (diff g f) (S++T) = 3 := by omega
  let D := diff g f
  let A := diff f g
  let Q := dbl85 f S T
  let U := zeros85 f S T
  obtain ⟨vals,cross,_⟩ := twoCases06 o free low d3
  simp only [Prod.mk.injEq] at vals
  have b : D.E S T = 1 := vals.1
  have q4 : Q.length = 4 := vals.2.1
  have a3 : edges A S = 3 := vals.2.2.1
  have u8 : U.length = 8 := (vals.2.2).2.2.1
  have h8 : f.E U Q = 8 := (vals.2.2).2.2.2
  obtain ⟨dom,cap⟩ := combined85 s r
  change charge85 f U Q + cross85 f (dbl85 f S S) Q T ≤
    Q.length * ((zeros85 f S (S++T)).length - 7) at cap
  rw [q4] at cap
  have zero : charge85 f U Q = 0 := by
    unfold Q at cap ⊢
    omega
  have rem : t g S T 7 + 2*D.E S S + 2*D.E S T + A.E T T ≤ 3 :=
    residualThree o free low d3
  have tt := twice A T
  have none : A.E T T = 0 := by omega
  have ss := twice A S
  have budget : q g S T 7 + D.E S S + D.E S T = A.E S S + A.E S T := s.bs r
  have limit : q g S T 7 ≤ 9 := by
    rw [← o.degree]
    exact List.length_filter_le _ _
  have top : A.E T S ≤ 4 := by rw [A.flip]; omega
  have obtainEdge : ∃ i ∈ T, 0 < D.d i S := by
    apply Classical.byContradiction
    intro no
    have v (L : V) (sub : L ⊆ T) : D.E L S = 0 := by
      induction L with
      | nil => rfl
      | cons i l ih =>
        have t1 := ih (fun _ h => sub (List.mem_cons.mpr (.inr h)))
        have t2 : ¬ 0 < D.d i S := fun h => no ⟨i,sub (by simp),h⟩
        change D.d i S + D.E l S = 0
        omega
    have z := v T (fun _ h => h)
    rw [D.flip] at z
    omega
  obtain ⟨y,hy,lossy⟩ := obtainEdge
  obtain ⟨x,hx,yx⟩ := D.get lossy
  have xy := D.sym yx
  have gy := g.pos hx (de.mp yx).1
  have old := s.ext y hy
  have balance := bal g f y S
  change g.d y S + A.d y S = f.d y S + D.d y S at balance
  have count : 1*Q.length ≤ A.E Q S := by
    apply A.lower
    intro i hi
    obtain ⟨it,h⟩ := List.mem_filter.mp hi
    have two : f.d i S = 2 := by simpa using h
    have eq := bal g f i S
    have := s.ext i it
    unfold A
    omega
  have upper : D.d y S ≤ 1 := by
    have p : D.d y S ≤ g.d y S := (D.nd s.ns y).length_le_of_subset (by
      intro i hi
      exact g.mem.mpr ⟨(D.mem.mp hi).1,(de.mp (D.mem.mp hi).2).1⟩)
    omega
  have noGain : A.d y S = 0 := by
    have split := part A T S (fun i => f.d i S == 2)
    by_cases two : f.d y S = 2
    · have high : 1*Q.length < A.E Q S := by
        apply extra07 (w:=fun i => A.d i S) (a:=y) (by simp [Q,dbl85,hy,two])
        · intro i hi
          obtain ⟨it,h⟩ := List.mem_filter.mp hi
          have twoi : f.d i S = 2 := by simpa using h
          have eq := bal g f i S
          have := s.ext i it
          unfold A
          omega
        · omega
      unfold Q dbl85 at high q4
      omega
    · have point : A.d y S ≤ A.E (T.filter (fun i => !(f.d i S == 2))) S :=
        point07 A (by simp [hy,two])
      unfold Q dbl85 at count q4
      omega
  have fy : f.d y S = 0 := by omega
  have yu : y ∈ U := by simp [U,zeros85,hy,fy]
  have noTT (i : Nat) (hi : i ∈ T) : A.d i T = 0 := by
    have h : A.d i T ≤ A.E T T := point07 A hi
    omega
  have high : 9 ≤ g.d y T := by
    have h := low y (by simp [hy])
    rw [f.add] at h
    have e := bal g f y T
    change g.d y T + A.d y T = f.d y T + D.d y T at e
    have := noTT y hy
    omega
  have neighbor := cover07 f U Q dom zero (h8.trans u8.symm) yu
  obtain ⟨z,hz,yz⟩ := f.get neighbor
  obtain ⟨zt,h0⟩ := List.mem_filter.mp hz
  have fz : f.d z S = 0 := by simpa using h0
  have gyz : g.e y z := by
    apply Classical.byContradiction
    intro no
    have e := A.pos zt (de.mpr ⟨yz,no⟩)
    have := noTT y hy
    omega
  have gz : g.d z S = 0 := by
    have le := smSub (A:=[y,z]) (B:=T) (by simp [g.ne gyz])
      (by intro i hi; simp at hi; rcases hi with rfl|rfl <;> assumption)
      (fun i => D.d i S)
    change D.d y S + (D.d z S + 0) ≤ D.E T S at le
    rw [D.flip] at le
    have e : g.d z S + A.d z S = f.d z S + D.d z S := bal g f z S
    omega
  have small := large07 s hx hy (de.mp xy).1 high ⟨z,g.mem.mpr ⟨zt,gyz⟩,gz⟩
  exact matched07 s r d3 a3 hx hy xy high small
end Mine
#print axioms Mine.fourDeletions
