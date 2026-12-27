import Budget85
namespace Mine
open Graph
set_option maxHeartbeats 1500000
variable {g f : Graph} {S T : V} {v : Nat}
def rest02 (f : Graph) (S : V) := S.filter (fun y => !(f.d y S == 2))
theorem split02 (a f : Graph) (S : V) (x : Nat) :
    a.d x S = a.d x (dbl85 f S S) + a.d x (rest02 f S) := by
  have h := part a S [x] (fun y => f.d y S == 2)
  rw [a.flip S, a.flip _ [x], a.flip _ [x]] at h
  simpa [E,dbl85,rest02] using h

theorem size02 (f : Graph) (S : V) :
    S.length = (dbl85 f S S).length + (rest02 f S).length := by
  have aux (L : V) (p : Nat → Bool) :
      L.length = (L.filter p).length + (L.filter (fun y => !p y)).length := by
    induction L with
    | nil => simp
    | cons x L ih => cases h : p x <;> simp [h] at ih ⊢ <;> omega
  exact aux S (fun y => f.d y S == 2)

theorem paths02 (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T))
    (d3 : edges (diff g f) (S++T) = 3) :
    let Q := dbl85 f S T
    let P := dbl85 f S S
    let X := rest02 f S
    let U := zeros85 f S T
    7 * Q.length + f.E Q Q + cross85 f X Q S ≤
      Q.length * X.length + cross85 f P Q T + f.E U Q := by
  intro Q P X U
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  have cap := (residualZeros o free low d3).1
  have pack (A : V) (sub : A ⊆ Q) :
      (A.map (fun z => f.E (f.N z (S++T)) X)).sum ≤ A.length * X.length := by
    induction A with
    | nil => simp
    | cons z A ih =>
      have t := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      have zt := (List.mem_filter.mp (sub (show z ∈ z::A by simp))).1
      have u : f.E (f.N z (S++T)) X ≤ X.length := by
        rw [f.flip]
        apply f.upper
        intro x hx
        have xs := (List.mem_filter.mp hx).1
        apply f.one (f.nd s.nd z)
        intro i hi j hj xi xj
        obtain ⟨iw,zi⟩ := f.mem.mp hi
        obtain ⟨jw,zj⟩ := f.mem.mp hj
        exact free x (by simp [xs]) z (by simp [zt]) (by intro h; subst z; exact s.sep xs zt)
          i iw j jw xi zi xj zj
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have both : cross85 f X Q S + cross85 f X Q T ≤ Q.length * X.length := by
    have h := pack Q (fun _ x => x)
    rw [← weighted85] at h
    simpa [cross85] using h
  have rows (Y : V) (sub : Y ⊆ T) :
      f.E Y Q + f.E (dbl85 f S Y) Q =
      cross85 f X Q Y + cross85 f P Q Y + f.E (zeros85 f S Y) Q := by
    induction Y with
    | nil => simp [E,dbl85,cross85,zeros85]
    | cons y Y ih =>
      have h := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      have yt := sub (show y ∈ y::Y by simp)
      have u := cap y (by simp [yt])
      have a : f.d y S = f.d y P + f.d y X := split02 f f S y
      have b := congrArg (fun t => f.d y Q * t) a
      simp only [Nat.mul_add] at b
      have casesy : f.d y S = 0 ∨ f.d y S = 1 ∨ f.d y S = 2 := by omega
      rcases casesy with c|c|c <;>
        simp [E,dbl85,cross85,zeros85,c,Nat.mul_succ] at h b ⊢ <;> omega
  have l := f.lower (A:=Q) (B:=T) (r:=7) (by
    intro x hx
    obtain ⟨xt,h⟩ := List.mem_filter.mp hx
    have two : f.d x S = 2 := by simpa using h
    have a := s.freg r (show x ∈ S++T by simp [xt])
    rw [f.add] at a
    omega)
  rw [f.flip] at l
  have b : f.E T Q + f.E Q Q = cross85 f X Q T + cross85 f P Q T + f.E U Q :=
    rows T (fun _ x => x)
  omega
#print axioms paths02
end Mine
