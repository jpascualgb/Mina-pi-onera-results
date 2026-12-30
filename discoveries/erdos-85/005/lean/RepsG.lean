import InjectE
import Links
namespace Mine
open Graph TagH03

def canonF (a t : Nat) := (min a t,max a t)
def repsF (d : Graph) : V → List (Nat × Nat)
  | [] => []
  | a::l => (d.N a l).map (canonF a) ++ repsF d l

theorem repsLenF (d : Graph) (W : V) : (repsF d W).length = edges d W := by
  induction W <;> simp_all [repsF,edges,Graph.d]

theorem repsMemF {d : Graph} {W : V} {a b : Nat} (ha : a ∈ W) (hb : b ∈ W)
    (e : d.e a b) : canonF a b ∈ repsF d W := by
  induction W with
  | nil => cases ha
  | cons y l ih =>
    rw [repsF,List.mem_append]
    rcases List.mem_cons.mp ha with rfl|u
    · exact .inl (List.mem_map.mpr ⟨b,d.mem.mpr ⟨(List.mem_cons.mp hb).resolve_left
        (Ne.symm (d.ne e)),e⟩,rfl⟩)
    rcases List.mem_cons.mp hb with rfl|w
    · exact .inl (List.mem_map.mpr ⟨a,d.mem.mpr ⟨u,d.sym e⟩,by simp [canonF,Nat.min_comm,Nat.max_comm]⟩)
    exact .inr (ih u w)

theorem ndMapF {A B : Type} {l : List A} (nd : l.Nodup) (c : A → B)
    (inj : ∀ a ∈ l, ∀ b ∈ l, c a = c b → a=b) : (l.map c).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih n (fun u hu v hv => inj u (by simp [hu]) v (by simp [hv]))⟩
    intro m
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp m
    exact h ((inj b (by simp [hb]) a (by simp) eq) ▸ hb)

theorem ndBillF {g : Graph} {Y U : V} (ny : Y.Nodup) (nu : U.Nodup)
    (c : Nat → Nat → TagH03)
    (inj : ∀ y ∈ Y, ∀ t ∈ g.N y U, ∀ z ∈ Y, ∀ s ∈ g.N z U,
        c y t = c z s → y = z ∧ t = s) : (billH03 g U Y c).Nodup := by
  have eq : billH03 g U Y c = (arcs g Y U).map (fun p => c p.1 p.2) := by
    simp [billH03,arcs,List.map_flatMap,Function.comp_def]
  rw [eq]
  apply ndMapF (arcNd g ny nu)
  rintro ⟨y,t⟩ h ⟨z,s⟩ k e
  obtain ⟨hy,ht,gy⟩ := arcMem.mp h
  obtain ⟨hz,hs,gz⟩ := arcMem.mp k
  exact Prod.ext_iff.mpr (inj y hy t (g.mem.mpr ⟨ht,gy⟩) z hz s (g.mem.mpr ⟨hs,gz⟩) e)

def awayF (x : Nat) (p : Nat × Nat) := decide (p.1 ≠ x ∧ p.2 ≠ x)

theorem awaySizeF {d : Graph} {W : V} {x : Nat} (nd : W.Nodup) (hx : x ∈ W) :
    ((repsF d W).filter (awayF x)).length + d.d x W ≤ edges d W := by
  let B := repsF d W
  let J := (d.N x W).map (canonF x)
  have n : J.Nodup := ndMapF (d.nd nd x) _ (by
    intro a _ b _ eq
    simp only [canonF,Prod.mk.injEq] at eq
    omega)
  have sub : J ⊆ B.filter (fun p => !awayF x p) := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    refine List.mem_filter.mpr ⟨repsMemF hx (d.mem.mp ha).1 (d.mem.mp ha).2,?_⟩
    by_cases h : x ≤ a
    · simp [awayF,canonF,Nat.min_eq_left h]
    · simp [awayF,canonF,Nat.max_eq_left (show a ≤ x by omega)]
  have h := n.length_le_of_subset sub
  have count (l : List (Nat × Nat)) :
      (l.filter (awayF x)).length + (l.filter (fun p => !awayF x p)).length = l.length := by
    induction l with
    | nil => rfl
    | cons a t ih => cases e : awayF x a <;> simp [e] <;> omega
  have z := count (repsF d W)
  unfold J B at h
  rw [List.length_map] at h
  rw [repsLenF] at z
  unfold Graph.d
  omega


theorem reindexF {g : Graph} {A : V} {x : Nat} (n : A.Nodup) (h : x ∈ A) :
    let U := A.erase x
    (x::U).Nodup ∧ (∀ t, t ∈ x::U ↔ t ∈ A) ∧ (∀ y, g.d y (x::U) = g.d y A) := by
  intro U
  have p : A.Perm (x::U) := List.perm_cons_erase h
  exact ⟨p.nodup_iff.mp n,fun _ => p.mem_iff.symm,fun y => (p.filter (g.e y)).length_eq.symm⟩

theorem ndSecondF {g : Graph} {x : Nat} {U : V}
    (nd : (x::U).Nodup) (fg : Free g (x::U)) :
    (billH03 g U (g.N x (x::U)) (fun _ => dst)).Nodup := by
  apply ndBillF (g.nd nd x) (List.nodup_cons.mp nd).2
  intro a ha t ht b hb s hs eq
  have ts := TagH03.dst.inj eq
  subst s
  obtain ⟨ta,at'⟩ := g.mem.mp ht
  have ne : x ≠ t := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ ta)
  exact ⟨secondStepUniqueH04T1 fg (by simp) (List.mem_cons_of_mem _ ta)
    (g.mem.mp ha).1 (g.mem.mp hb).1 ne (g.mem.mp ha).2 at'
    (g.mem.mp hb).2 (g.mem.mp hs).2,rfl⟩
end Mine
