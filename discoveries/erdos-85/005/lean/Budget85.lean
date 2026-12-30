import Parity85
namespace Mine
open Graph

def dbl85 (f : Graph) (S X : V) := X.filter (fun y => f.d y S == 2)
def cross85 (f : Graph) (P Q T : V) :=
  (T.map (fun y => f.d y Q * f.d y P)).sum

theorem weighted85 (f : Graph) (Q T R : V) :
    (T.map (fun y => f.d y Q * f.d y R)).sum =
    (Q.map (fun z => f.E (f.N z T) R)).sum := by
  induction Q with
  | nil => induction T <;> simp_all [d,N]
  | cons z Q ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction T with
    | nil => simp [E,N]
    | cons y T h =>
      have eq : f.e y z = f.e z y := Bool.eq_iff_iff.mpr ⟨f.sym,f.sym⟩
      by_cases a : f.e z y <;>
        simp [E,d,N,eq,a,Nat.succ_mul] at h ⊢ <;> omega

theorem pathBudget85 {g f : Graph} {S T : V}
    (s : Source g S T 7) (r : Target f S T 7) :
    let Q := dbl85 f S T
    let R := zeros85 f S (S++T)
    (T.map (fun y => f.d y Q * f.d y R)).sum ≤ Q.length * R.length := by
  intro Q R
  rw [weighted85]
  have aux (A : V) (sub : A ⊆ Q) :
      (A.map (fun z => f.E (f.N z T) R)).sum ≤ A.length * R.length := by
    induction A with
    | nil => simp
    | cons z A ih =>
      have tail := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      obtain ⟨zt,hz⟩ := List.mem_filter.mp (sub (show z ∈ z::A by simp))
      have two : f.d z S = 2 := by simpa using hz
      have ub : f.E (f.N z T) R ≤ R.length := by
        rw [f.flip]
        apply f.upper
        intro x hx
        obtain ⟨xw,hx0⟩ := List.mem_filter.mp hx
        have zero : f.d x S = 0 := by simpa using hx0
        apply f.one (f.nd s.nt z)
        intro i hi j hj xi xj
        obtain ⟨it,zi⟩ := f.mem.mp hi
        obtain ⟨jt,zj⟩ := f.mem.mp hj
        exact r.1 x xw z (by simp [zt]) (by intro h; subst x; omega)
          i (by simp [it]) j (by simp [jt]) xi zi xj zj
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact aux Q (fun _ h => h)

theorem mass85 (f : Graph) (S X : V) :
    X.length + (dbl85 f S X).length ≤ f.E X S + (zeros85 f S X).length := by
  induction X with
  | nil => simp [E,dbl85,zeros85]
  | cons x X ih =>
    by_cases h : f.d x S = 0 <;> by_cases k : f.d x S = 2 <;>
      simp [E,dbl85,zeros85,h,k] at ih ⊢ <;> omega

theorem dom85 {g f : Graph} {S T : V}
    (s : Source g S T 7) (r : Target f S T 7) (y : Nat) (yt : y ∈ T) :
    f.d y (dbl85 f S S) + f.d y (dbl85 f S T) ≤
    f.d y (zeros85 f S (S++T)) := by
  have yw : y ∈ S++T := by simp [yt]
  have b := mass85 f S (f.N y (S++T))
  have a : (f.N y (S++T)).length = 9 := s.freg r yw
  have u := f.upper (A:=S) (B:=f.N y (S++T)) (by
    intro x hx
    apply f.one (f.nd s.nd y)
    intro i hi j hj xi xj
    obtain ⟨iw,yi⟩ := f.mem.mp hi
    obtain ⟨jw,yj⟩ := f.mem.mp hj
    exact r.1 x (by simp [hx]) y yw (by intro h; subst x; exact s.sep hx yt)
       i iw j jw xi yi xj yj)
  rw [f.flip] at u
  have e1 : dbl85 f S (f.N y (S++T)) = f.N y (dbl85 f S S ++ dbl85 f S T) := by
    simp [dbl85,N,List.filter_append,List.filter_filter,Bool.and_comm]
  have e2 : zeros85 f S (f.N y (S++T)) = f.N y (zeros85 f S (S++T)) := by
    simp [zeros85,N,List.filter_filter,Bool.and_comm]
  rw [e1,e2] at b
  rw [← f.add]
  unfold d
  have := s.size
  omega


theorem combined85 {g f : Graph} {S T : V}
    (s : Source g S T 7) (r : Target f S T 7) :
    let Q := dbl85 f S T
    let P := dbl85 f S S
    let R := zeros85 f S (S++T)
    let U := zeros85 f S T
    (∀ y ∈ U, f.d y Q ≤ f.d y U) ∧
    charge85 f U Q + cross85 f P Q T ≤ Q.length * (R.length - 7) := by
  intro Q P R U
  have zero (y : Nat) (h : f.d y S = 0) : f.d y R = f.d y U ∧ f.d y P = 0 := by
    have z (A : V) (sub : A ⊆ S) : f.d y A = 0 := by
      apply Classical.byContradiction; intro hn
      obtain ⟨x,hx,a⟩ := f.get (show 0 < f.d y A by omega)
      have := f.pos (sub hx) a
      omega
    have eq : R = zeros85 f S S ++ U := by simp [R,U,zeros85,List.filter_append]
    rw [eq,f.add,z (zeros85 f S S) (fun _ h' => (List.mem_filter.mp h').1),Nat.zero_add]
    exact ⟨rfl,z P (fun _ h' => (List.mem_filter.mp h').1)⟩
  constructor
  · intro y hy
    obtain ⟨yt,h⟩ := List.mem_filter.mp hy
    have a := dom85 s r y yt
    rw [(zero y (by simpa using h)).1] at a
    exact Nat.le_trans (Nat.le_add_left _ _) a
  have cost (Y : V) (sub : Y ⊆ T) :
      ((zeros85 f S Y).map (fun y => f.d y Q * (f.d y U - 1))).sum + cross85 f P Q Y + f.E Y Q ≤
      (Y.map (fun y => f.d y Q * f.d y R)).sum := by
    induction Y with
    | nil => simp [cross85,E,zeros85]
    | cons y Y ih =>
      have tail := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      have a : f.d y P + f.d y Q ≤ f.d y R := dom85 s r y (sub (by simp))
      by_cases h : f.d y S = 0
      · obtain ⟨e,b⟩ := zero y h
        have m : f.d y Q * (f.d y U - 1) + f.d y Q ≤ f.d y Q * f.d y R := by
          by_cases t : f.d y Q = 0
          · simp [t]
          · rw [← Nat.mul_succ,show (f.d y U - 1).succ = f.d y R by omega]
            exact Nat.le_refl _
        simp only [cross85,E,zeros85,List.filter_cons,h,beq_self_eq_true,
          List.map_cons,List.sum_cons,b,Nat.mul_zero,ite_true] at tail ⊢
        omega
      · have m : f.d y Q * f.d y P + f.d y Q ≤ f.d y Q * f.d y R := by
          by_cases t : f.d y Q = 0
          · simp [t]
          · rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left _ (by omega)
        simp [cross85,E,zeros85,h] at tail ⊢
        omega
  have c := cost T (fun _ h => h)
  have p := pathBudget85 s r
  have floor := f.lower (A:=Q) (B:=T) (r:=7) (by
    intro x hx
    obtain ⟨xt,h⟩ := List.mem_filter.mp hx
    have two : f.d x S = 2 := by simpa using h
    have a := s.freg r (show x ∈ S++T by simp [xt])
    rw [f.add] at a
    omega)
  rw [f.flip, Nat.mul_comm] at floor
  rw [Nat.mul_sub]
  have joint : charge85 f U Q + cross85 f P Q T + f.E T Q ≤ Q.length * R.length := Nat.le_trans c p
  omega


theorem parityFromGraph85 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T)) :
    let Q := dbl85 f S T
    let P := dbl85 f S S
    let R := zeros85 f S (S++T)
    let U := zeros85 f S T
    2 * f.E U Q + cross85 f P Q T = 2 * U.length + Q.length * (R.length - 7) →
      2 ∣ f.E U Q := by
  intro Q P R U tight
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  obtain ⟨dom,budget⟩ := combined85 s r
  exact saturation85 f U Q (cross85 f P Q T) (R.length - 7) dom budget tight

#print axioms Mine.parityFromGraph85
end Mine

