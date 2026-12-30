import MatchG
import LinkG

namespace Mine

set_option maxHeartbeats 1200000

def edgeH06F (i j : Nat) := if i < j then (i,j) else (j,i)

def linkH06F (g f : Graph) (W : V) (x t a : Nat) : Prop :=
  a ∈ W ∧ retainedH04T2 g f x a ∧ g.e t a

theorem memLinkH06F {g f : Graph} {W : V} {x y z t a : Nat}
    (l : linkH06F g f W x t a) (ht : t = y ∨ t = z) :
    a ∈ originalLinksH05 g f W x y z := by
  have hZ : a ∈ ZH05 g f W x :=
    List.mem_filter.mpr ⟨g.mem.mpr ⟨l.1,l.2.1.1⟩,l.2.1.2⟩
  refine List.mem_filter.mpr ⟨hZ,?_⟩
  have k := l.2.2
  rcases ht with h|h <;> subst t <;> simp [k]

private theorem lost6 {g f : Graph} {i j : Nat} (d : (diff g f).e i j) :
    g.e i j ∧ ¬f.e i j := by
  cases u : g.e i j <;> cases w : f.e i j <;>
    simp [diff,u,w] at d ⊢

-- Los testigos a y b son únicos por lado cuando existen.
-- Pueden coincidir entre lados distintos.
theorem classifyH06F {g f : Graph} {v x y z : Nat} {S T : V}
    {Q : List (Nat × Nat)} (o : Original g v S T 9)
    (hx : x ∈ S++T) (hy : y ∈ S++T) (hz : z ∈ S++T)
    (xy : x ≠ y) (xz : x ≠ z) (q : exactQH05 g f (S++T) x y z Q) :
    let L := linkH06F g f (S++T) x
    let D := diff g f
    let K := retainedH04T2 g f y z
    ∃ a b, ∀ p ∈ Q,
      D.e y z ∧ p = edgeH06F y z ∨
      (L y a ∧ D.e y a ∧ K) ∧ p = edgeH06F y a ∨
      (L z b ∧ D.e z b ∧ K) ∧ p = edgeH06F z b ∨
      (L y a ∧ L z b ∧ f.e y a ∧ f.e z b) ∧ p = edgeH06F a b := by
  intro L D K
  have up {i : Nat} (h : i ∈ S++T) : i ∈ v :: (S++T) :=
    List.mem_cons.mpr (.inr h)
  have pick (t : Nat) (ht : t ∈ S++T) (xt : x ≠ t) :
      ∃ a, ∀ i, L t i → i = a := by
    by_cases h : ∃ a, L t a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun i hi => o.free x (up hx) t (up ht) xt i (up hi.1)
        a (up ha.1) hi.2.1.1 hi.2.2 ha.2.1.1 ha.2.2⟩
    · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨a,ya⟩ := pick y hy xy
  obtain ⟨b,zb⟩ := pick z hz xz
  refine ⟨a,b,?_⟩
  rintro ⟨i,j⟩ h
  have m := (q.2 _).mp h
  simp only [doubleH05,pairMarkH04T2,retainedH04T2] at m
  obtain ⟨hi,hj,lt,_,_,d,mi,mj⟩ := m
  have ne := Nat.ne_of_lt lt
  have gd := (lost6 d).1
  have dg := g.sym gd
  have dd := (diff g f).sym d
  have yy : ¬g.e y y := fun k => g.ne k rfl
  have zz : ¬g.e z z := fun k => g.ne k rfl
  have sy : g.e z y → g.e y z := fun k => g.sym k
  have sf : f.e z y → f.e y z := fun k => f.sym k
  have u := ya i
  have u' := ya j
  have w := zb i
  have w' := zb j
  have l : edgeH06F i j = (i,j) := by simp [edgeH06F,lt]
  have r : edgeH06F j i = (i,j) := by
    simp [edgeH06F,Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  simp only [L,D,K,linkH06F,retainedH04T2] at u u' w w' ⊢
  rcases mi with (m|m)|⟨xi,(m|m)⟩ <;>
    rcases mj with (n|n)|⟨xj,(n|n)⟩ <;> grind

private theorem count6 {α : Type} {Q : List α} (nd : Q.Nodup)
    (P A B R : Prop) (u v w t : α)
    (h : ∀ i ∈ Q, P ∧ i = u ∨ A ∧ i = v ∨ B ∧ i = w ∨ R ∧ i = t)
    (dis : P ∨ R → ¬(A ∨ B)) :
    Q.length ≤ 2 ∧ (2 ≤ Q.length → P ∧ R ∨ A ∧ B) ∧
    (0 < Q.length → P ∨ A ∨ B ∨ R) := by
  cases Q with
  | nil => simp
  | cons i l =>
    have hi := h i (by simp)
    cases l with
    | nil =>
      simp
      grind
    | cons j l =>
      have hj := h j (by simp)
      cases l with
      | nil =>
        simp at nd ⊢
        grind
      | cons k l =>
        have hk := h k (by simp)
        simp only [List.nodup_cons,List.mem_cons] at nd
        by_cases c : P ∨ R
        · have nc := dis c
          grind
        · grind

theorem consumeH06F {g f : Graph} {v : Nat} {S T : V}
    (o : Original g v S T 9) : ConsumeH05F g f v S T := by
  intro x e y z he _ hy hz _ xy xz Q q
  let W := S ++ T
  let D := diff g f
  have hx : x ∈ W := by
    rcases he with h|h
    · exact List.mem_append.mpr (.inl h.1)
    · exact List.mem_append.mpr (.inr h.1)
  have ny := (diff f g).ne xy
  have nz := (diff f g).ne xz
  obtain ⟨a,b,c⟩ := classifyH06F o hx hy hz ny nz q
  let L := linkH06F g f W x
  let K := retainedH04T2 g f y z
  let A := L y a ∧ D.e y a ∧ K
  let B := L z b ∧ D.e z b ∧ K
  let R := L y a ∧ L z b ∧ f.e y a ∧ f.e z b
  have dis : D.e y z ∨ R → ¬(A ∨ B) := by
    rintro (d|r) (m|m)
    · exact (lost6 d).2 m.2.2.2
    · exact (lost6 d).2 m.2.2.2
    · exact (lost6 m.2.1).2 r.2.2.1
    · exact (lost6 m.2.1).2 r.2.2.2
  obtain ⟨bd,two,one⟩ := count6 q.1 (D.e y z) A B R _ _ _ _ c dis
  have both (h : 2 ≤ Q.length) : L y a ∧ L z b ∧ (D.e y z ∨ D.e y a) := by
    rcases two h with ⟨d,r⟩|⟨i,j⟩
    · exact ⟨r.1,r.2.1,.inl d⟩
    · exact ⟨i.1,j.1,.inr i.2.1⟩
  have block (t i : Nat) (ht : t ∈ W) (xt : x ≠ t)
      (ex : e = 1) (vt : g.e v t) (l : L t i) : False := by
    have vx : g.e v x := by
      rcases he with h|h
      · exact o.near x h.1
      · omega
    have up {j : Nat} (h : j ∈ W) : j ∈ v :: W :=
      List.mem_cons.mpr (.inr h)
    have vi : v = i := o.free x (up hx) t (up ht) xt v (by simp) i
      (up l.1) (g.sym vx) (g.sym vt) l.2.1.1 l.2.2
    have nv : v ∉ W := (List.nodup_cons.mp o.nd).1
    exact nv (vi.symm ▸ l.1)
  have side : (g.d v [y,z] = 1 → g.e v y ∨ g.e v z) ∧
      (g.d v [y,z] = 2 → g.e v y ∧ g.e v z) := by
    rw [show g.d v [y,z] = ([y,z].filter (g.e v)).length from rfl]
    cases h : g.e v y <;> cases k : g.e v z <;> simp [List.filter,h,k]
  refine ⟨bd,?_,?_,?_⟩
  · intro ex s
    by_cases k : 2 ≤ Q.length
    · obtain ⟨l,r,_⟩ := both k
      rcases side.1 s with t|t
      · exact (block y a hy ny ex t l).elim
      · exact (block z b hz nz ex t r).elim
    · omega
  · intro ex s h
    obtain ⟨u,w⟩ := side.2 s
    rcases one h with d|i|j|r
    · exact d
    · exact (block y a hy ny ex u i.1).elim
    · exact (block z b hz nz ex w j.1).elim
    · exact (block y a hy ny ex u r.1).elim
  · intro _ s h
    have ys := (List.mem_append.mp hy).resolve_right
      (fun t => o.far y t (side.2 s).1)
    refine ⟨y,ys,?_⟩
    obtain ⟨i,_,d⟩ := both h
    have m : ∃ j, j ∈ D.N y W := by
      rcases d with d|d
      · exact ⟨z,D.mem.mpr ⟨hz,d⟩⟩
      · exact ⟨a,D.mem.mpr ⟨i.1,d⟩⟩
    obtain ⟨j,hj⟩ := m
    change 0 < (D.N y W).length
    cases eq : D.N y W with
    | nil => simp [eq] at hj
    | cons => simp

end Mine
