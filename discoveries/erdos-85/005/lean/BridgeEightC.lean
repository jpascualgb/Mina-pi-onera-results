import BalanceEightA
namespace Mine
open Graph

private theorem tightW (f : Graph) (X Y : V)
    (h : ∀ x ∈ X, f.d x Y ≤ 1) (eq : X.length ≤ f.E X Y) :
    ∀ x ∈ X, f.d x Y = 1 := by
  induction X with
  | nil => simp
  | cons a X ih =>
    have i := h a (by simp)
    have t := fun x (hx : x ∈ X) => h x (List.mem_cons_of_mem _ hx)
    have l := f.upper t
    rw [show f.E (a::X) Y = f.d a Y + f.E X Y by simp [E],List.length_cons] at eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · exact ih t (by omega) x hx

set_option maxHeartbeats 1500000 in
theorem hitEight {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (w : Nat) (ws : w ∈ S) (zero : f.d w S = 0) :
    ∃ z ∈ doublesH03 f S (S++T), g.e w z := by
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨cap,_,_⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  have ww : w ∈ S++T := List.mem_append.mpr (.inl ws)
  let U := f.N w (S++T)
  have ul : U.length = 9 := s.freg r ww
  have ut : U ⊆ T := by
    intro a ha
    obtain ⟨m,e⟩ := f.mem.mp ha
    rcases List.mem_append.mp m with h|h
    · have := f.pos h e
      omega
    · exact h
  apply Classical.byContradiction
  intro no
  have sub : doublesH03 f S U ⊆ (diff f g).N w (S++T) := by
    intro a ha
    obtain ⟨au,d2⟩ := List.mem_filter.mp ha
    obtain ⟨m,e⟩ := f.mem.mp au
    exact (diff f g).mem.mpr ⟨m,de.mpr ⟨e,fun ge =>
      no ⟨a,List.mem_filter.mpr ⟨m,d2⟩,ge⟩⟩⟩
  have nd : (doublesH03 f S U).Nodup := (f.nd s.nd w).filter _
  have small : (doublesH03 f S U).length ≤ 1 :=
    Nat.le_trans (nd.length_le_of_subset sub) (bd w ww).1
  have count (X : V) (incl : X ⊆ U) :
      8 * X.length ≤ f.E X T + (doublesH03 f S X).length := by
    induction X with
    | nil => simp
    | cons a X ih =>
      have l := ih (fun _ hx => incl (List.mem_cons_of_mem _ hx))
      have m := (f.mem.mp (incl (by simp : a ∈ a::X))).1
      have c := cap a m
      have deg : f.d a (S++T) = 9 := s.freg r m
      rw [f.add] at deg
      by_cases h : f.d a S = 2 <;> simp [E,doublesH03,h] at l ⊢ <;> omega
  have cnt := count U (fun _ h => h)
  rw [f.flip] at cnt
  have tl : T.length = 71 := by have := s.total; have := s.size; omega
  have hi (a : Nat) (ha : a ∈ T) : f.d a U ≤ 1 :=
    commonCountH05T3 s.nd free ww (List.mem_append.mpr (.inr ha))
      (fun h => s.sep ws (h.symm ▸ ha))
  have exact1 := tightW f T U hi (by omega)
  have sum (X : V) (incl : X ⊆ U) : f.E X U = X.length := by
    induction X with
    | nil => simp [E]
    | cons a X ih =>
      have h := ih (fun _ hx => incl (List.mem_cons_of_mem _ hx))
      have i := exact1 a (ut (incl (by simp)))
      simp [E,i] at h ⊢
      omega
  have := sum U (fun _ h => h)
  rw [twice] at this
  omega
end Mine
