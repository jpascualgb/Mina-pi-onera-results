import Bound
namespace Mine
open Graph
set_option linter.unusedVariables false
abbrev sm (A : V) (w : Nat → Nat) := (A.map w).sum
theorem smadd (A : V) (w z : Nat → Nat) :
 sm A (fun x => w x + z x) = sm A w + sm A z := by
 induction A <;> simp_all [sm] <;> omega
theorem smle {A : V} {w z : Nat → Nat} (h : ∀ x ∈ A, w x ≤ z x) :
 sm A w ≤ sm A z := by
 induction A with
 | nil => simp [sm]
 | cons x l ih =>
  exact Nat.add_le_add (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem smperm {A B : V} (p : A.Perm B) (w : Nat → Nat) : sm A w = sm B w := by
 induction p with
 | nil => rfl
 | cons _ _ ih => simp [sm] at *; omega
 | swap => simp [sm]; omega
 | trans _ _ i j => exact i.trans j
theorem smSub {A B : V} (nd : A.Nodup) (sub : A ⊆ B) (w : Nat → Nat) :
 sm A w ≤ sm B w := by
 induction A generalizing B with
 | nil => simp [sm]
 | cons x l ih =>
  obtain ⟨n,d⟩:=List.nodup_cons.mp nd
  have b:=ih d (B:=B.erase x) (by
   intro i hi
   by_cases e : i=x
   · exact False.elim (n (e ▸ hi))
   exact (List.mem_erase_of_ne e).mpr (sub (by simp [hi])))
  have p := List.perm_cons_erase (sub (by simp : x ∈ x::l))
  have t := smperm p w
  simp only [sm,List.map_cons,List.sum_cons] at b t ⊢
  omega
theorem smSplit {A B : V} (nd : A.Nodup) (sub : A ⊆ B) (w : Nat → Nat)
 (u : ∀ x ∈ B, w x ≤ 1) : sm B w + A.length ≤ B.length + sm A w := by
 have b:=smSub nd sub (fun x => 1-w x)
 have eq (X : V) (s : X ⊆ B) : sm X (fun x => 1-w x)+sm X w=X.length := by
  induction X with
  | nil => simp [sm]
  | cons x l ih =>
   have h:=ih (fun {_} hi => s (List.mem_cons.mpr (.inr hi)))
   have t:=u x (s (by simp))
   simp only [sm,List.map_cons,List.sum_cons,List.length_cons] at h ⊢
   omega
 have :=eq A sub
 have :=eq B (fun _ h => h)
 omega
theorem smBlock (g : Graph) (S T : V) (w : Nat → Nat) :
 sm S (fun x => sm (g.N x T) w) = sm T (fun y => g.d y S * w y) := by
 induction S with
 | nil => simp [sm,d,N]; induction T with
   | nil => rfl
   | cons i l hi => simp only [List.map_cons,List.sum_cons,Nat.zero_add]; exact hi
 | cons x l ih =>
  change sm (g.N x T) w + sm l (fun x => sm (g.N x T) w) = _
  rw [ih]
  clear ih
  induction T with
  | nil => simp [sm,N]
  | cons y ys ih =>
   have h : g.e y x=g.e x y := Bool.eq_iff_iff.mpr ⟨g.sym,g.sym⟩
   cases e:g.e x y <;> simp [sm,N,d,h,e,Nat.succ_mul] at ih ⊢ <;> omega
theorem smCat (A B : V) (w : Nat → Nat) : sm (A++B) w=sm A w+sm B w := by simp [sm]
theorem smTwo (A : V) (w : Nat → Nat) : sm A (fun x => 2*w x)=2*sm A w := by
 simp only [Nat.two_mul,smadd]
end Mine
