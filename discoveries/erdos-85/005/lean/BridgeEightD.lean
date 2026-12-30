import BridgeEightC
import Odd
namespace Mine
open Graph

set_option maxHeartbeats 2000000 in
theorem excludeEmptyEight {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (x8 : (doublesH03 f S (S++T)).length = 8)
    (k0 : doublesH03 f S S = []) : False := by
  let A := doublesH03 f S (S++T)
  let W := zeros85 f S (S++T)
  let L := zeros85 f S S
  let B := diff g f
  let R := (S++T).filter (fun a => 0 < B.d a (S++T))
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨cap,_,_⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  obtain ⟨bb,meet,sat⟩ := balanceEight o free low four x8
  have atT : A ⊆ T := by
    intro a ha
    obtain ⟨m,p⟩ := List.mem_filter.mp ha
    exact (List.mem_append.mp m).resolve_left fun h => by
      have q : a ∈ doublesH03 f S S := List.mem_filter.mpr ⟨h,p⟩
      simp [k0] at q
  have simple (a : Nat) (ha : a ∈ S) : f.d a S ≤ 1 := by
    have q := cap a (List.mem_append.mpr (.inl ha))
    by_cases h : f.d a S = 2
    · have m : a ∈ doublesH03 f S S := List.mem_filter.mpr ⟨ha,by simp [h]⟩
      simp [k0] at m
    · omega
  have ls (w : Nat) : w ∈ L ↔ w ∈ W ∧ w ∈ S := by
    simp [L,W,zeros85]
    grind
  have cnt (U : V) (incl : U ⊆ S) : (zeros85 f S U).length + f.E U S = U.length := by
    induction U with
    | nil => simp [E,zeros85]
    | cons a U ih =>
      have q := ih (fun _ hx => incl (List.mem_cons_of_mem _ hx))
      have i := simple a (incl (by simp))
      by_cases h : f.d a S = 0 <;> simp [E,zeros85,h] at q ⊢ <;> omega
  have odd : L.length % 2 = 1 := by
    have z := cnt S (fun _ hx => hx)
    rw [twice] at z
    have := o.degree
    unfold L
    omega
  have countB (U : V) :
      (U.filter (fun a => 0 < B.d a (S++T))).length ≤ B.E U (S++T) := by
    induction U with
    | nil => simp [E]
    | cons a U ih =>
      by_cases h : 0 < B.d a (S++T) <;> simp [E,h] at ih ⊢ <;> omega
  have rb : R.length ≤ 2 * edges B (S++T) := by
    rw [← twice]
    exact countB _
  have E0 := (edgeInputsH03 o free (fun a ha => (bd a ha).2) nb).1
  refine emptyH04F (A:=A) (W:=W) (L:=L) (R:=R) o free low four E0
    (fun x hx => (bd x hx).1) rfl x8 k0 (fun _ h => (List.mem_filter.mp h).1)
    ls (s.ns.filter _) odd rb ?_ ?_ meet (fun a ha => bb a (atT ha)) ?_ ?_
  · intro x hx t ht e
    have tw : t ∈ S++T := List.mem_append.mpr (.inr ht)
    have h := bal g f t (S++T)
    have z : f.d t (S++T) = 9 := s.freg r tw
    have i : 9 ≤ g.d t (S++T) := s.low t ht
    have m := (diff f g).pos hx ((diff f g).sym e)
    have pos : 0 < (diff g f).d t (S++T) := by omega
    exact List.mem_filter.mpr ⟨tw,decide_eq_true pos⟩
  · intro z hz
    obtain ⟨zw,p⟩ := List.mem_filter.mp hz
    obtain ⟨b,hb,e⟩ := B.get (of_decide_eq_true p)
    exact ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true (B.pos zw (B.sym e))⟩,B.sym e⟩
  · intro b hb c hc e
    exact Nat.le_of_eq (sat c hc b (f.mem.mpr ⟨atT hb,f.sym e⟩)).1
  · intro w hw
    exact hitEight o free low four w ((ls w).mp hw).2 (eq_of_beq (List.mem_filter.mp hw).2)
end Mine
