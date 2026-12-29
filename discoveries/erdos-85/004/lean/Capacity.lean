import Costs
namespace Mine
open Graph
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {g f : Graph} {S T : V} {x y z : Nat}
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s

theorem dis (hx : x ∈ S) (hy : y ∈ S) (xy : x≠y) :
 ∀ i ∈ g.N x T, ∀ j ∈ g.N y T, i ≠ j := by
 intro i hi j hj e
 subst j; exact s.toFrame.separate hx hy xy i hi hj
theorem capacity (hx : x ∈ S) (A : V) (nd : A.Nodup) (sub : A ⊆ T) :
 8*g.d x T + A.length ≤ 71 + g.E (g.N x T) A := by
 have b:=smSplit nd sub (fun i => g.d i (g.N x T))
   (fun i hi => g.one (g.nd s.nt x) (s.toFrame.singleton hx hi))
 change g.E T (g.N x T) + A.length ≤ T.length + g.E A (g.N x T) at b
 rw [g.flip T,g.flip A,s.toFrame.sizeT] at b
 have l:=s.toFrame.inc hx
 omega
theorem apart (hx : x ∈ S) (hy : y ∈ S) (xy : g.e x y) :
 g.E (g.N x T) (g.N y T)=0 := by
 have gap:=s.toFrame.edgeGap hx hy xy
 have aux (A : V) (sub : A ⊆ g.N x T) : g.E A (g.N y T)=0 := by
  induction A with
  | nil => rfl
  | cons i l ih =>
   have z : g.d i (g.N y T)=0 := by
    apply Classical.byContradiction; intro hn; have h : 0 < g.d i (g.N y T) := by omega
    obtain ⟨j,hj,e⟩:=g.get h
    exact gap i (sub (by simp)) j hj e
   have b:=ih (fun {_} h => sub (List.mem_cons.mpr (.inr h)))
   change g.d i (g.N y T)+g.E l _=0
   omega
 exact aux _ (fun _ h => h)
end Source
def loss (g : Graph) (T : V) (x y : Nat) := g.d y T - g.E (g.N x T) (g.N y T)
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s

theorem maxCross (hx : x ∈ S) (hy : y ∈ S) :
 g.E (g.N x T) (g.N y T) ≤ g.d x T :=
 g.upper (fun i hi => g.one (g.nd s.nt y) (s.toFrame.singleton hy (g.mem.mp hi).1))
theorem shortage (hx : x ∈ S) (A : V) (nd : A.Nodup) (sub : A ⊆ S) :
 sm A (loss g T x) + 8*g.d x T ≤ 71 := by
 let w:=fun i => 1-g.d i (g.N x T)
 have eq (Y : V) (sy : Y ⊆ T) : sm Y w + g.E Y (g.N x T)=Y.length := by
  induction Y with
  | nil => rfl
  | cons i l ih =>
   have h:=ih (fun {_} h => sy (List.mem_cons.mpr (.inr h)))
   have b:=g.one (g.nd s.nt x) (s.toFrame.singleton hx (sy (by simp : i ∈ i::l)))
   simp only [sm,E,List.map_cons,List.sum_cons,List.length_cons,w] at h ⊢
   omega
 have le : sm A (loss g T x) ≤ sm A (fun y => sm (g.N y T) w) := by
  apply smle
  intro y _
  have e:=eq (g.N y T) (fun _ hi => (g.mem.mp hi).1)
  rw [g.flip] at e
  unfold loss d;omega
 have up:=smSub nd sub (fun y => sm (g.N y T) w)
 rw [smBlock g S T] at up
 have u : sm T (fun y => g.d y S*w y) ≤ sm T w :=
  smle fun i hi => by simpa using Nat.mul_le_mul_right (w i) (s.ext i hi)
 have e:=eq T (fun _ h => h)
 rw [g.flip,s.toFrame.sizeT] at e
 have l:=s.toFrame.inc hx
 omega
end Source
end Mine
