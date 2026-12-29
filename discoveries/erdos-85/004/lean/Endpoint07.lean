import BridgeFinal06
namespace Mine
open Graph
set_option maxHeartbeats 6000000
variable {g f : Graph} {S T : V} {x y : Nat}

theorem extra07 {L : V} {w : Nat → Nat} {m a : Nat}
    (ha : a ∈ L) (lo : ∀ i ∈ L, m ≤ w i) (hi : m < w a) :
    m * L.length < sm L w := by
  induction L with
  | nil => simp at ha
  | cons i l ih =>
    have li := lo i (by simp)
    have ll : ∀ z ∈ l, m ≤ w z := fun z hz => lo z (by simp [hz])
    have all (B : V) (b : ∀ z ∈ B, m ≤ w z) : m*B.length ≤ sm B w := by
      induction B with
      | nil => simp [sm]
      | cons j t it =>
        have a1 := b j (by simp)
        have a2 := it (fun z hz => b z (by simp [hz]))
        simp only [sm,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at a2 ⊢
        omega
    have le := all l ll
    rcases List.mem_cons.mp ha with h|h
    · subst i
      simp only [sm,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at le ⊢
      omega
    · have lt := ih h ll
      simp only [sm,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at lt ⊢
      omega

theorem point07 (a : Graph) {L B : V} (h : x ∈ L) : a.d x B ≤ a.E L B := by
  have v := smSub (A:=[x]) (B:=L) (by simp) (by intro i hi; simp at hi; subst i; exact h) (fun z => a.d z B)
  simpa [sm,E] using v

theorem partner07 (s : Source g S T 7) (r : Target f S T 7)
    (d3 : edges (diff g f) (S++T) = 3) (a3 : edges (diff f g) S = 3)
    (hx : x ∈ S) (lossx : 0 < (diff g f).d x T) :
    ∃ w ∈ S, (diff f g).e x w ∧ g.E (g.N x T) (g.N w T) ≤ 1 := by
  let A := diff f g
  let c := cost g f S T
  have cx : 2 ≤ c x := by unfold c cost; omega
  apply Classical.byContradiction
  intro no
  let z := fun i => c i - (if i = x then 1 else 0)
  have pay : ∀ i ∈ S, ∀ j ∈ S, A.e i j → 1+1 ≤ z i + z j := by
    intro i hi j hj ij
    have edge := (de.mp ij).1
    have charge : 2*g.E (g.N i T) (g.N j T) ≤ c i+c j := s.chargePair r hi hj edge
    by_cases h : i = x
    · subst i
      have b : ¬ g.E (g.N x T) (g.N j T) ≤ 1 := fun e => no ⟨j,hj,ij,e⟩
      simp [z,Ne.symm (A.ne ij)]
      omega
    by_cases k : j = x
    · subst j
      have b : ¬ g.E (g.N x T) (g.N i T) ≤ 1 := fun e => no ⟨i,hi,A.sym ij,e⟩
      rw [g.flip] at charge
      simp [z,h]
      omega
    have b := s.pairPay r hi hj ij
    change 2 ≤ (cost g f S T i - (if i = x then 1 else 0)) +
      (cost g f S T j - (if j = x then 1 else 0))
    rw [ite_eq_right h,ite_eq_right k]
    split at b <;> split at b <;> omega
  have paid := exchange A S (fun _ => 1) z pay
  simp only [Nat.mul_one] at paid
  have cap := smle (A:=S) (w:=fun i => A.d i S * z i) (z:=z) (by
    intro i hi
    have h : A.d i S ≤ 1 := s.matchingThree r (by omega) hi
    simpa using Nat.mul_le_mul_right (z i) h)
  have tot : sm S (fun i => A.d i S) = 2*edges (diff f g) S := twice A S
  have limit : sm S c ≤ 2*edges (diff g f) (S++T) := s.budget
  let one := fun i : Nat => if i = x then 1 else 0
  have strict := smSub (A:=[x]) (B:=S) (by simp) (by intro i hi; simp at hi; subst i; exact hx) one
  have eq : sm [x] one = 1 := by simp [sm,one]
  have up : sm S z + sm S one ≤ sm S c := by
    rw [← smadd]
    apply smle
    intro i _
    by_cases e : i=x
    · subst i; simp [z,one]; omega
    · simp [z,one,e]
  omega

theorem scarce07 (s : Source g S T 7) (hx : x ∈ S) (hy : y ∈ T)
    (xy : g.e x y) (high : 9 ≤ g.d y T) (L : V) (nd : L.Nodup) (sub : L ⊆ S) :
    sm L (loss g T x) + 8*g.d x T < 71 := by
  let w := fun i => 1-g.d i (g.N x T)
  have eq (Y : V) (sy : Y ⊆ T) : sm Y w + g.E Y (g.N x T)=Y.length := by
    induction Y with
    | nil => rfl
    | cons i l ih =>
      have h := ih (fun _ a => sy (List.mem_cons.mpr (.inr a)))
      have b := g.one (g.nd s.nt x) (s.toFrame.singleton hx (sy (by simp : i ∈ i::l)))
      simp only [sm,E,List.map_cons,List.sum_cons,List.length_cons,w] at h ⊢
      omega
  have le : sm L (loss g T x) ≤ sm L (fun i => sm (g.N i T) w) := by
    apply smle
    intro i _
    have h := eq (g.N i T) (fun _ hi => (g.mem.mp hi).1)
    rw [g.flip] at h
    unfold loss d
    omega
  have up := smSub nd sub (fun i => sm (g.N i T) w)
  rw [smBlock g S T] at up
  have u : sm T (fun i => g.d i S*w i) ≤ sm T w :=
    smle fun i hi => by simpa using Nat.mul_le_mul_right (w i) (s.ext i hi)
  have e := eq T (fun _ h => h)
  rw [g.flip,s.toFrame.sizeT] at e
  have inc : 8*g.d x T < g.E (g.N x T) T := by
    apply extra07 (w:=fun i => g.d i T) (a:=y) (g.mem.mpr ⟨hy,xy⟩)
    · intro i hi
      have it := (g.mem.mp hi).1
      have h := s.low i it
      rw [g.add] at h
      have := s.ext i it
      omega
    · exact high
  omega

theorem matched07 (s : Source g S T 7) (r : Target f S T 7)
    (d3 : edges (diff g f) (S++T) = 3) (a3 : edges (diff f g) S = 3)
    (hx : x ∈ S) (hy : y ∈ T) (xy : (diff g f).e x y) (high : 9 ≤ g.d y T)
    (small : g.d x T ≤ 7) : False := by
  obtain ⟨w,hw,xw,cut⟩ := partner07 s r d3 a3 hx ((diff g f).pos hy xy)
  have x7 : g.d x T = 7 := Nat.le_antisymm small (s.floor hx)
  obtain ⟨p,hp,xp⟩ := s.hasPartner hx x7
  have xp0 := s.apart hx hp xp
  have xpne := g.ne xp
  have xwne := (diff f g).ne xw
  have pw : p ≠ w := by intro eq; subst w; exact (de.mp xw).2 xp
  have self := s.maxCross hx hx
  have even := twice g (g.N x T)
  have fp := s.floor hp
  have fw := s.floor hw
  have strict := scarce07 s hx hy (de.mp xy).1 high
  by_cases big : 8 ≤ g.d w T
  · have bound := strict [x,p,w] (by simp [xpne,xwne,pw])
      (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> assumption)
    simp only [sm,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,loss] at bound
    omega
  obtain ⟨z,hz,isol⟩ := s.isolated
  have ez := s.exactBlock hz isol
  have zx : x ≠ z := by intro e; subst z; exact isol p hp xp
  have zp : p ≠ z := by intro e; subst z; exact isol x hx (g.sym xp)
  have zw : w ≠ z := by intro e; subst z; omega
  have top := s.maxCross hx hz
  have bound := strict [x,p,w,z] (by simp [xpne,xwne,pw,zx,zp,zw])
    (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;> assumption)
  simp only [sm,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,loss] at bound
  omega
end Mine
