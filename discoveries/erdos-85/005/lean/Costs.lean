import Weights
namespace Mine
open Graph
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {g f : Graph} {S T : V} {x y z : Nat}

def cost (g f : Graph) (S T : V) (x : Nat) :=
 2*(diff g f).d x T + (diff g f).d x S + (diff g f).E (g.N x T) T
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s

theorem budget : sm S (cost g f S T) ≤ 2*edges (diff g f) (S++T) := by
 let b:=diff g f
 have l : sm S (fun x => b.E (g.N x T) T) ≤ b.E T T := by
  change sm S (fun x => sm (g.N x T) (fun i => b.d i T)) ≤ sm T _
  rw [smBlock]
  exact smle (fun i hi => by simpa using Nat.mul_le_mul_right (b.d i T) (s.ext i hi))
 rw [← twice,joinE]
 unfold cost
 rw [smadd,smadd,smTwo]
 change 2*b.E S T + b.E S S + sm S (fun x => b.E (g.N x T) T) ≤ b.E S S + 2*b.E S T + b.E T T
 omega
theorem smallcost (d : edges (diff g f) (S++T) ≤ 2) {A : V} (nd : A.Nodup) (sub : A ⊆ S) :
 sm A (cost g f S T) ≤ 4 :=
 Nat.le_trans (smSub nd sub _) (Nat.le_trans (s.budget (f:=f)) (by omega))
include r
theorem cut (hx : x ∈ S) (hy : y ∈ S) (xy : f.e x y) :
 g.E (g.N x T) (g.N y T) ≤ (diff g f).d x T + (diff g f).d y T +
 (diff g f).E (g.N x T) T := by
 let b:=diff g f
 let X:=g.N x T
 let Y:=g.N y T
 let C:=X.filter (f.e x)
 let D:=Y.filter (f.e y)
 have subx : C ⊆ X := fun _ h => (List.mem_filter.mp h).1
 have suby : D ⊆ Y := fun _ h => (List.mem_filter.mp h).1
 have rem (i : Nat) : ((g.N i T).filter (f.e i)).length + b.d i T = (g.N i T).length := by
  unfold b d N
  clear s r subx suby C D X Y
  induction T with
  | nil => rfl
  | cons j l ih =>
   cases e:g.e i j <;> cases t:f.e i j <;> simp [diff,e,t] at ih ⊢ <;> omega
 have cx : C.length+b.d x T=X.length := rem _
 have dy : D.length+b.d y T=Y.length := rem _
 have one := smSplit (w:=fun i => g.d i Y) ((g.nd s.nt x).filter (f.e x)) subx
  (fun i hi => g.one (g.nd s.nt y) (s.toFrame.singleton hy (g.mem.mp hi).1))
 change g.E X Y + C.length ≤ X.length + g.E C Y at one
 have two := smSplit (w:=fun i => g.d i C) ((g.nd s.nt y).filter (f.e y)) suby (by
  intro i hi
  apply g.one ((g.nd s.nt x).filter _)
  exact fun a ha c hc => s.toFrame.singleton hx (g.mem.mp hi).1 a (subx ha) c (subx hc))
 change g.E Y C + D.length ≤ Y.length + g.E D C at two
 rw [g.flip Y C,g.flip D C] at two
 have three : g.E C D ≤ b.E X T := by
  apply Nat.le_trans _ (smSub ((g.nd s.nt x).filter _) subx (fun i => b.d i T))
  apply smle
  intro i hi
  obtain ⟨it,_⟩:=g.mem.mp (subx hi)
  apply (g.nd ((g.nd s.nt y).filter (f.e y)) i).length_le_of_subset
  intro j hj
  obtain ⟨jd,ij⟩:=g.mem.mp hj
  have jt:=(g.mem.mp (suby jd)).1
  refine b.mem.mpr ⟨jt,de.mpr ⟨ij,?_⟩⟩
  intro e
  have eq:=r.free x (by simp [hx]) j (by simp [jt]) (by intro h;subst j;exact s.sep hx jt)
    y (by simp [hy]) i (by simp [it]) xy (f.sym (List.mem_filter.mp jd).2)
    (List.mem_filter.mp hi).2 (f.sym e)
  exact s.sep hy (eq.symm ▸ it)
 change g.E X Y ≤ b.d x T+b.d y T+b.E X T
 omega
theorem chargePair (hx : x ∈ S) (hy : y ∈ S) (xy : f.e x y) :
 2*g.E (g.N x T) (g.N y T) ≤ cost g f S T x + cost g f S T y := by
 have a:=s.cut r hx hy xy
 have b:=s.cut r hy hx (f.sym xy)
 rw [g.flip] at b
 unfold cost;omega
end Source
end Mine
