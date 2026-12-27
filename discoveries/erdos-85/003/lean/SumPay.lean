import Tag
import Unpaid
namespace Mine
open Graph
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {g f : Graph} {S T : V} {x y z : Nat}

theorem exchange (a : Graph) (W : V) (w z : Nat → Nat)
 (h : ∀ i ∈ W, ∀ j ∈ W, a.e i j → w i+w j ≤ z i+z j) :
 sm W (fun i => a.d i W*w i) ≤ sm W (fun i => a.d i W*z i) := by
 have ident (b : Nat → Nat) (i : Nat) :
  sm (a.N i W) (fun _ => b i) = a.d i W*b i := by
  unfold d
  generalize a.N i W=L
  induction L with
  | nil => simp [sm]
  | cons _ l ih => simp [sm,Nat.succ_mul] at ih ⊢;omega
 have le : sm W (fun i => a.d i W*w i + sm (a.N i W) w) ≤
  sm W (fun i => a.d i W*z i + sm (a.N i W) z) := by
  apply smle
  intro i hi
  rw [← ident w i,← ident z i,← smadd,← smadd]
  exact smle (fun j hj => h i hi j (a.mem.mp hj).1 (a.mem.mp hj).2)
 rw [smadd,smadd,smBlock,smBlock] at le
 omega
def unpaid (g f : Graph) (S T : V) (x : Nat) : Nat :=
 if short g S T 7 x then 0 else if cost g f S T x=0 then 1 else 0
def fee (g : Graph) (S T : V) (x : Nat) : Nat := if tag g S T x then 2 else 1
def paid (g f : Graph) (S T : V) (x : Nat) : Nat :=
 if short g S T 7 x then 0 else if cost g f S T x=0 then 0 else 1
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s

include r
theorem transfer :
 sm S (unpaid g f S T) + (diff f g).E S S ≤ sm S (fun x => (diff f g).d x S * fee g S T x) := by
 let u:=unpaid g f S T
 let a:=diff f g
 have b : sm S u ≤ sm S (fun i => g.d i S * u i) := by
  apply smle
  intro i hi
  by_cases h : short g S T 7 i
  · simp [u,unpaid,h]
  have p:=(s.high hi h).2
  exact Nat.le_mul_of_pos_left _ p
 rw [← smBlock] at b
 apply Nat.le_trans (Nat.add_le_add_right b _)
 change sm S _ + sm S (fun i => a.d i S) ≤ _
 rw [← smadd]
 apply smle
 intro i hi
 have one:=g.one s.ns (s.mat i hi)
 have l : sm (g.N i S) u ≤ (g.N i S).length := by
  generalize g.N i S=L
  induction L with
  | nil => simp [sm]
  | cons j l ih =>
   have h:u j ≤ 1 := by unfold u unpaid;split <;> (try split) <;> omega
   simp only [sm,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢;omega
 change sm (g.N i S) u ≤ g.d i S at l
 by_cases active : ∃ j ∈ g.N i S, u j ≠ 0
 · obtain ⟨j,hj,h⟩:=active
   obtain ⟨js,ij⟩:=g.mem.mp hj
   have n:¬short g S T 7 j := by intro e;simp [u,unpaid,e] at h
   have z:cost g f S T j=0 := by
    apply Classical.byContradiction;intro v;simp [u,unpaid,n,v] at h
   have p:=s.forceAdd r js hi (g.sym ij) n z
   have t:tag g S T i := List.any_eq_true.mpr ⟨j,js,by simp [ij,n]⟩
   simp only [fee,t,ite_true];unfold a;omega
 have zero : sm (g.N i S) u = 0 := by
  generalize g.N i S=L at active ⊢
  induction L with
  | nil => rfl
  | cons j l ih =>
   have h : u j=0 := by apply Classical.byContradiction;intro e;exact active ⟨j,by simp,e⟩
   change u j + sm l u=0
   rw [h,ih (by rintro ⟨k,hk,h⟩;exact active ⟨k,by simp [hk],h⟩)]
 rw [zero,Nat.zero_add]
 exact Nat.le_mul_of_pos_right _ (by unfold fee;split <;> decide)
end Source
end Mine
