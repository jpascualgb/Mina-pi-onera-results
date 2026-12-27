import Arithmetic
namespace Mine
open Graph
variable {g f : Graph} {S T : V}

theorem incidentBudget (a : Graph) {z : Nat} {U : V} (hz : z ∈ U) :
    a.d z U ≤ edges a U := by
 obtain ⟨X,Y,h⟩ := List.append_of_mem hz
 rw [h]
 have e := twice a (X++(z::Y))
 rw [joinE,a.flip X (z::Y)] at e
 have c : a.E (z::Y) X = a.d z X + a.E Y X := by simp [E]
 have t : a.E (z::Y) (z::Y) = 2*a.d z Y + a.E Y Y := by
  have b := joinE a [z] Y
  simpa [E,d,N,a.irr] using b
 rw [c,t] at e
 rw [a.add]
 have h0 : a.d z (z::Y) = a.d z Y := by simp [d,N,a.irr]
 omega

def zeros85 (f : Graph) (S U : V) := U.filter (fun y => f.d y S == 0)

theorem pack85 (s : Source g S T 7) (r : Target f S T 7)
 {z : Nat} (hz : z ∈ S++T) (lo : 2 ≤ f.d z S) :
 (9-f.d z S)*(f.d z S-1) ≤ (zeros85 f S (S++T)).length := by
 let Z := zeros85 f S (S++T)
 have cost (U : V) :
    U.length + (if z ∈ U then f.d z S - 1 else 0) ≤
    f.E U S + (zeros85 f S U).length := by
  induction U with
  | nil => simp [zeros85]
  | cons x U ih =>
    by_cases a : z = x
    · subst x
      have h : f.d z S ≠ 0 := by omega
      simp [E,zeros85,h] at ih ⊢ <;> omega
    · by_cases h : f.d x S = 0 <;>
       simp [E,zeros85,h,a] at ih ⊢ <;> omega
 have one {x w : Nat} {U : V} (hx : x ∈ S++T) (hw : w ∈ S++T) (ne : x ≠ w)
     (nd : U.Nodup) (sub : U ⊆ S++T) : f.d x (f.N w U) ≤ 1 := by
  apply f.one (f.nd nd w)
  intro i hi j hj xi xj
  obtain ⟨ai,wi⟩ := f.mem.mp hi
  obtain ⟨aj,wj⟩ := f.mem.mp hj
  exact r.1 x hx w hw ne i (sub ai) j (sub aj) xi wi xj wj
 have m := f.lower (A:=f.N z T) (B:=Z) (r:=f.d z S-1) (by
  intro w hw
  obtain ⟨wt,zw⟩ := f.mem.mp hw
  have ww : w ∈ S++T := by simp [wt]
  have u : z ∈ f.N w (S++T) := f.mem.mpr ⟨hz,f.sym zw⟩
  have b := cost (f.N w (S++T))
  rw [ite_eq_left u] at b
  have a : (f.N w (S++T)).length = 9 := s.freg r ww
  have q := f.upper (A:=S) (B:=f.N w (S++T)) (fun x hx =>
   one (by simp [hx]) ww (by intro eq; subst x; exact s.sep hx wt) s.nd (fun _ h => h))
  rw [f.flip] at q
  have l : zeros85 f S (f.N w (S++T)) = f.N w Z := by
   simp [N,Z,zeros85,List.filter_filter,Bool.and_comm]
  rw [l] at b
  have size := s.size
  change f.d w Z ≥ _
  change f.d z S - 1 ≤ (f.N w Z).length
  omega)
 rw [f.flip] at m
 have ub := f.upper (A:=Z) (B:=f.N z T) (by
  intro y hy
  obtain ⟨yw,zy⟩ := List.mem_filter.mp hy
  have zero : f.d y S = 0 := by simpa using zy
  exact one yw hz (by intro eq; subst y; omega) s.nt (fun i hi => by simp [hi]))
 have eq : f.d z S + (f.N z T).length = 9 := by
  have a := s.freg r hz
  rw [f.add] at a
  exact a
 rw [Nat.mul_comm,show 9 - f.d z S = (f.N z T).length by omega]
 exact Nat.le_trans m ub

theorem residualZeros {v : Nat} (o : Original g v S T 9)
 (free : Free f (S++T)) (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T))
 (d3 : edges (diff g f) (S++T) = 3) :
 (∀ z ∈ S++T, f.d z S ≤ 2) ∧ (∃ z ∈ S++T, f.d z S = 2) ∧
 7 ≤ (zeros85 f S (S++T)).length ∧ (zeros85 f S (S++T)).length ≤ 8 + (diff g f).E S T ∧
 (diff g f).E S T ≤ 1 := by
 have s : Source g S T 7 := sourceOf (m:=7) o
 have r : Target f S T 7 := ⟨free,low⟩
 have res := residualThree o free low d3
 have even := twice (diff g f) S
 have noSS : (diff g f).E S S = 0 := by omega
 have loss : (diff g f).E (S++T) S = (diff g f).E S T := by
  rw [ea,noSS,(diff g f).flip T S, Nat.zero_add]
 have size := o.size
 rw [List.length_cons] at size
 have ls := o.degree
 have g1 (x : Nat) (hx : x ∈ S++T) : g.d x S ≤ 1 := by
  rcases List.mem_append.mp hx with a|a
  · exact g.one s.ns (s.mat x a)
  · exact s.ext x a
 have aux (X : V) (hx : ∀ x ∈ X, x ∈ S++T) :
     g.E X S + (zeros85 f S X).length ≤ X.length + (diff g f).E X S := by
  induction X with
  | nil => simp [E,zeros85]
  | cons x X ih =>
   have i := ih (fun y hy => hx y (by simp [hy]))
   have j := g1 x (hx x (by simp))
   have k := bal g f x S
   by_cases e : f.d x S = 0 <;> simp [E,zeros85,e] at i ⊢ <;> omega
 have a := aux (S++T) (fun _ h => h)
 have b := g.lower (A:=S) (B:=S++T) (r:=8) s.inside
 rw [g.flip] at b
 have cap : (zeros85 f S (S++T)).length ≤ 8 + (diff g f).E S T := by omega
 have strong (z : Nat) (hz : z ∈ S++T) (lo : 2 ≤ f.d z S) :
     f.d z S = 2 ∧ 7 ≤ (zeros85 f S (S++T)).length := by
  have hi : f.d z S ≤ 4 := by
   have h := g1 z hz
   have bs := bal g f z S
   rcases List.mem_append.mp hz with x|x
   · have ma := s.matchingThree r (by omega) x
     omega
   · have t := bal g f z (S++T)
     have l := s.low z x
     have e := s.freg r hz
     have k := incidentBudget (diff g f) hz
     rw [(diff f g).add] at t
     omega
  exact zeroCap _ _ lo hi (pack85 s r hz lo) (by omega)
 have hit : ∃ z ∈ S++T, 2 ≤ f.d z S := by
  apply Classical.byContradiction
  intro h
  have mass := f.lower (A:=S) (B:=S++T) (r:=9) (fun x hx => low x (by simp [hx]))
  rw [f.flip] at mass
  have u := f.upper (A:=S++T) (B:=S) (fun x hx => Nat.le_of_not_gt (fun e => h ⟨x,hx,e⟩))
  omega
 obtain ⟨z,hz,lo⟩ := hit
 obtain ⟨eq,ge⟩ := strong z hz lo
 refine ⟨?_,⟨z,hz,eq⟩,ge,cap,by omega⟩
 intro x hx
 by_cases h : 2 ≤ f.d x S
 · exact Nat.le_of_eq (strong x hx h).1
 · omega
#print axioms Mine.residualZeros
end Mine
