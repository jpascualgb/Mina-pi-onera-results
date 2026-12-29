import Budget85
namespace Mine
open Graph
set_option maxHeartbeats 1500000
variable {g f : Graph} {S T : V}

theorem point04 (a : Graph) {x : Nat} {X : V} (hx : x ∈ X) (Y : V) :
    a.d x Y ≤ a.E X Y := by
  induction X with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [E,List.map_cons,List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | t
    · omega
    · exact Nat.le_trans (ih t) (Nat.le_add_left _ _)

theorem sub04 (a : Graph) {x : Nat} {X Y : V} (hx : X.Nodup) (h : X ⊆ Y) :
    a.d x X ≤ a.d x Y := by
  apply (a.nd hx x).length_le_of_subset
  intro z hz
  obtain ⟨i,j⟩ := a.mem.mp hz
  exact a.mem.mpr ⟨h i,j⟩

theorem reach04 (s : Source g S T 7) (r : Target f S T 7)
    (cap : ∀ z ∈ S++T, f.d z S ≤ 2) (noSS : (diff g f).E S S = 0)
    {x : Nat} (xs : x ∈ S) (zero : f.d x S = 0) :
    f.E (f.N x T) (dbl85 f S S) ≤ 1 + (diff g f).E S T := by
  let P := dbl85 f S S
  let A := diff f g
  let B := diff g f
  have pn : P.Nodup := s.ns.filter _
  have sub : P ⊆ S := fun _ h => (List.mem_filter.mp h).1
  have xp : x ∉ P := by simp [P,dbl85,zero]
  have px : (x::P).Nodup := List.nodup_cons.mpr ⟨xp,pn⟩
  have subx : x::P ⊆ S := by
    intro w h
    rcases List.mem_cons.mp h with rfl|t
    · exact xs
    · exact sub t
  have small : A.d x T ≤ 1 + B.d x T := by
    have old := point04 B xs S
    have a := s.inside x xs
    have b := s.freg r (show x ∈ S++T by simp [xs])
    rw [g.add] at a
    rw [f.add] at b
    have es := bal g f x S
    have et := bal g f x T
    unfold A B at *
    omega
  have pay (L : V) (h : L ⊆ P) : A.E L T ≤ B.E L T := by
    induction L with
    | nil => simp [E]
    | cons y ys ih =>
      have t := ih (fun _ hw => h (List.mem_cons.mpr (.inr hw)))
      obtain ⟨ys',eq⟩ := List.mem_filter.mp (h (show y ∈ y::ys by simp))
      have two : f.d y S = 2 := by simpa using eq
      have u := s.freg r (show y ∈ S++T by simp [ys'])
      rw [f.add] at u
      have l := s.floor ys'
      have e := bal g f y T
      simp only [A,B,E,List.map_cons,List.sum_cons] at t ⊢
      omega
  have own (y : Nat) (yt : y ∈ T) (xy : f.e x y) :
      f.d y P ≤ A.d y P + (if A.e x y then 1 else 0) := by
    by_cases old : g.e x y
    · have h : g.d y P = 0 := by
        apply Classical.byContradiction
        intro h
        obtain ⟨z,hz,yz⟩ := g.get (show 0 < g.d y P by omega)
        have u := sub04 (x:=y) g px subx
        have v := s.ext y yt
        have w := g.sym old
        have t := g.pos hz yz
        simp [d,N,w] at u t
        unfold d N at v h
        omega
      have e := bal g f y P
      unfold A
      omega
    · have a : A.e x y := de.mpr ⟨xy,old⟩
      have u := sub04 (x:=y) f px subx
      have v := cap y (by simp [yt])
      have w := f.sym xy
      rw [ite_eq_left a]
      simp [d,N,w] at u
      unfold d N at v ⊢
      omega
  have charge (L : V) (h : L ⊆ T) :
      f.E (f.N x L) P ≤ A.E L P + A.d x L := by
    induction L with
    | nil => simp [E,d,N]
    | cons y ys ih =>
      have t := ih (fun _ hw => h (List.mem_cons.mpr (.inr hw)))
      by_cases e : f.e x y
      · have u := own y (h (by simp)) e
        by_cases k : A.e x y <;> simp [E,d,N,e,k] at t u ⊢ <;> omega
      · by_cases k : A.e x y <;> simp [E,d,N,e,k] at t ⊢ <;> omega
  have c := charge T (fun _ h => h)
  rw [A.flip] at c
  have z := pay P (fun _ h => h)
  have both : B.E (x::P) T ≤ B.E S T := by
    rw [B.flip,B.flip S]
    have aux (L : V) : B.E L (x::P) ≤ B.E L S := by
      induction L with
      | nil => simp [E]
      | cons y ys ih =>
        have u := sub04 (x:=y) B px subx
        simp only [E,List.map_cons,List.sum_cons] at ih ⊢
        omega
    exact aux T
  have pair : B.d x T + B.E P T ≤ B.E S T := by
    simpa only [E,List.map_cons,List.sum_cons] using both
  change f.E (f.N x T) P ≤ 1 + B.E S T
  omega

theorem budgetP04 {v : Nat} (o : Original g v S T 9)
    (free : Free f (S++T)) (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T))
    (d3 : edges (diff g f) (S++T) = 3) :
    let P := dbl85 f S S
    let Q := dbl85 f S T
    let I := zeros85 f S S
    let R := zeros85 f S (S++T)
    let b := (diff g f).E S T
    (cross85 f P Q T : Int) ≤ (P.length : Int) * ((R.length : Int) - 7) -
        (I.length : Int) * ((P.length : Int) - 1 - (b : Int)) := by
  intro P Q I R b
  let U := zeros85 f S T
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  have res := residualThree o free low d3
  have even := twice (diff g f) S
  have noSS : (diff g f).E S S = 0 := by omega
  have cap := (residualZeros o free low d3).1
  have charge (L : V) (sub : L ⊆ T) :
      cross85 f P Q L + f.E L P ≤
      (L.map (fun y => f.d y P * f.d y R)).sum := by
    induction L with
    | nil => simp [cross85,E]
    | cons y ys ih =>
      have tail := ih (fun _ hw => sub (List.mem_cons.mpr (.inr hw)))
      have dom : f.d y P + f.d y Q ≤ f.d y R := dom85 s r y (sub (by simp))
      have k : f.d y Q * f.d y P + f.d y P ≤ f.d y P * f.d y R := by
        by_cases h : f.d y P = 0
        · simp [h]
        rw [Nat.mul_comm,← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      simp only [cross85,E,List.map_cons,List.sum_cons] at tail ⊢
      omega
  have lower := f.lower (A:=P) (B:=T) (r:=7) (by
    intro x hx
    obtain ⟨xs,h⟩ := List.mem_filter.mp hx
    have two : f.d x S = 2 := by simpa using h
    have a := s.freg r (show x ∈ S++T by simp [xs])
    rw [f.add] at a
    omega)
  rw [f.flip] at lower
  have per (z : Nat) (hz : z ∈ U) : f.E (f.N z T) P ≤ P.length := by
    obtain ⟨zt,_⟩ := List.mem_filter.mp hz
    rw [f.flip]
    apply f.upper
    intro x hx
    obtain ⟨xs,_⟩ := List.mem_filter.mp hx
    apply f.one (f.nd s.nt z)
    intro i hi j hj xi xj
    obtain ⟨it,zi⟩ := f.mem.mp hi
    obtain ⟨jt,zj⟩ := f.mem.mp hj
    exact free x (by simp [xs]) z (by simp [zt]) (by intro h; subst z; exact s.sep xs zt)
      i (by simp [it]) j (by simp [jt]) xi zi xj zj
  have total (L : V) (m : Nat) (h : ∀ z ∈ L, f.E (f.N z T) P ≤ m) :
      (L.map (fun z => f.E (f.N z T) P)).sum ≤ L.length * m := by
    induction L with
    | nil => simp
    | cons z zs ih =>
      have tail := ih (fun _ hw => h _ (List.mem_cons.mpr (.inr hw)))
      have top := h z (by simp)
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have hI := total I (1+b) (by
    intro x hx
    obtain ⟨xs,h⟩ := List.mem_filter.mp hx
    exact reach04 s r cap noSS xs (by simpa using h))
  have hU := total U P.length per
  have eq : R = I ++ U := by simp [R,I,U,zeros85,List.filter_append]
  have cost := charge T (fun _ h => h)
  rw [Nat.mul_comm 7] at lower
  have cost' : cross85 f P Q T + f.E T P ≤
      (T.map (fun y => f.d y R * f.d y P)).sum := by
    simpa only [Nat.mul_comm (f.d _ R)] using cost
  rw [weighted85, eq, List.map_append,List.sum_append] at cost'
  have main : cross85 f P Q T + P.length * 7 ≤ I.length * (1+b) + U.length * P.length := by omega
  have lift := Int.ofNat_le.mpr main
  rw [eq,List.length_append]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at lift ⊢
  simp only [Int.mul_sub,Int.mul_add,Int.mul_one] at lift ⊢
  rw [Int.mul_comm (P.length : Int) (I.length : Int),Int.mul_comm (P.length : Int) (U.length : Int)]
  omega

#print axioms budgetP04
end Mine
