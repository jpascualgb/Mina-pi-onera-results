import Std
namespace Mine
abbrev V := List Nat
structure Graph where
 e : Nat → Nat → Bool
 sym : ∀ {x y}, e x y → e y x
 irr : ∀ x, e x x = false
namespace Graph
variable (g : Graph)
def N (x : Nat) (A : V) := A.filter (g.e x)
def d (x : Nat) (A : V) := (g.N x A).length
@[simp] theorem mem {x y : Nat} {A : V} : y ∈ g.N x A ↔ y ∈ A ∧ g.e x y := List.mem_filter
theorem nd {A : V} (h : A.Nodup) (x : Nat) : (g.N x A).Nodup := h.filter _
theorem add (x : Nat) (A B : V) : g.d x (A++B) = g.d x A + g.d x B := by
 simp [d,N,List.filter_append]
theorem ne {x y : Nat} (h : g.e x y) : x ≠ y := by
 intro he; subst y; simp [g.irr] at h
theorem pos {x y : Nat} {A : V} (hy : y ∈ A) (e : g.e x y) : 0 < g.d x A :=
 List.length_pos_of_mem (g.mem.mpr ⟨hy,e⟩)
theorem get {x : Nat} {A : V} (h : 0 < g.d x A) : ∃ y ∈ A, g.e x y := by
 obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h)
 exact ⟨y,g.mem.mp hy⟩
theorem one {x : Nat} {A : V} (nd : A.Nodup)
 (h : ∀ a ∈ A, ∀ b ∈ A, g.e x a → g.e x b → a=b) : g.d x A ≤ 1 := by
 by_cases p : 0 < g.d x A
 · obtain ⟨y,hy,e⟩ := g.get p
   have sub : g.N x A ⊆ [y] := by
    intro z hz
    obtain ⟨hz,ez⟩ := g.mem.mp hz
    simp [h z hz y hy ez e]
   exact (g.nd nd x).length_le_of_subset sub
 · omega
theorem iso (A : V) (nd : A.Nodup) (odd : A.length%2=1)
 (m : ∀ x ∈ A, ∀ a ∈ A, ∀ b ∈ A, g.e x a → g.e x b → a=b) :
 ∃ x ∈ A, ∀ y ∈ A, ¬g.e x y := by
 by_cases p : ∃ a ∈ A, ∃ b ∈ A, g.e a b
 · obtain ⟨a,ha,b,hb,e⟩ := p
   have ne := g.ne e
   let R := (A.erase a).erase b
   have na := nd.erase a
   have mr (x : Nat) : x ∈ R ↔ x ≠ b ∧ x ≠ a ∧ x ∈ A := by
    unfold R; rw [na.mem_erase_iff,nd.mem_erase_iff]
   have sub : R ⊆ A := fun {x} hx => ((mr x).mp hx).2.2
   have size : R.length + 2 = A.length := by
    have ba := nd.mem_erase_iff.mpr ⟨Ne.symm ne,hb⟩
    have pos := List.length_pos_of_mem ba
    rw [List.length_erase_of_mem ha] at pos
    unfold R; rw [List.length_erase_of_mem ba,List.length_erase_of_mem ha]; omega
   obtain ⟨x,hx,h⟩ := iso R (na.erase b) (by omega)
     (fun i hi j hj k hk => m i (sub hi) j (sub hj) k (sub hk))
   refine ⟨x,sub hx,?_⟩
   intro y hy ex
   apply h y _ ex
   apply (mr y).mpr
   obtain ⟨xb,xa,_⟩ := (mr x).mp hx
   exact ⟨by intro eq; subst y; exact xa (m b hb x (sub hx) a ha (g.sym ex) (g.sym e)),
          by intro eq; subst y; exact xb (m a ha x (sub hx) b hb (g.sym ex) e),hy⟩
 · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (show A ≠ [] by intro h; simp [h] at odd)
   exact ⟨x,hx,fun y hy e => p ⟨x,hx,y,hy,e⟩⟩
termination_by A.length
decreasing_by unfold R at *; omega

def E (A B : V) := (A.map (fun x => g.d x B)).sum
theorem flip (A B : V) : g.E A B = g.E B A := by
 induction A with
 | nil => induction B with
   | nil => rfl
   | cons y ys h => simp [E,d,N] at h ⊢; exact h
 | cons x xs ih =>
   have aux (C : V) : g.E C (x::xs) = g.d x C + g.E C xs := by
    induction C with
    | nil => simp [E,d,N]
    | cons y ys h =>
     have eq : g.e y x = g.e x y := Bool.eq_iff_iff.mpr ⟨g.sym,g.sym⟩
     simp only [E,List.map_cons,List.sum_cons] at h ⊢
     rw [h]; simp [d,N,List.filter_cons,eq]; split <;> simp_all only [List.length_cons] <;> omega
   rw [aux,← ih]; simp [E]
theorem upper {A B : V} (h : ∀ x ∈ A, g.d x B ≤ 1) : g.E A B ≤ A.length := by
 induction A with
 | nil => simp [E]
 | cons x xs ih =>
   have a := h x (by simp)
   have b := ih (fun i hi => h i (by simp [hi]))
   simp only [E,List.map_cons,List.sum_cons,List.length_cons] at b ⊢; omega
theorem lower {A B : V} {r : Nat} (h : ∀ x ∈ A, r ≤ g.d x B) : r*A.length ≤ g.E A B := by
 induction A with
 | nil => simp [E]
 | cons x xs ih =>
   have a := h x (by simp)
   have b := ih (fun i hi => h i (by simp [hi]))
   simp only [E,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at b ⊢; omega
end Graph
end Mine

