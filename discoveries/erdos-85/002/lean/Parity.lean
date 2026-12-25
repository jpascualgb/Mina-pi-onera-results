import Charge
namespace Mine
open Graph
variable {g f : Graph} {S T : V} {m : Nat}
theorem capDegree {W : V} (nd : W.Nodup) (len : W.length=(m+2)*(m+2))
 (free : Free g W) (low : ∀ a ∈ W, m+2 ≤ g.d a W) (x : Nat) (hx : x ∈ W) :
 g.d x W ≤ m+3 := by
 let A := g.N x W
 let D := W.erase x
 have hd : D.length+1=W.length := by
  have pos := List.length_pos_of_mem hx
  unfold D; rw [List.length_erase_of_mem hx]; omega
 have up : g.E D A ≤ D.length := by
  apply g.upper
  intro b hb
  obtain ⟨ne,bw⟩ := nd.mem_erase_iff.mp hb
  apply g.one (g.nd nd x)
  intro i hi j hj bi bj
  obtain ⟨iw,xi⟩ := g.mem.mp hi
  obtain ⟨jw,xj⟩ := g.mem.mp hj
  exact free b bw x hx ne i iw j jw bi xi bj xj
 have lo : (m+1)*A.length ≤ g.E A D := by
  apply g.lower
  intro a ha
  have l := low a (g.mem.mp ha).1
  have le := (g.nd nd a).length_le_of_subset (show g.N a W ⊆ x::g.N a D from by
   intro i hi
   obtain ⟨iw,ai⟩ := g.mem.mp hi
   by_cases h : i=x
   · simp [h]
   · exact List.mem_cons.mpr (.inr (g.mem.mpr ⟨nd.mem_erase_iff.mpr ⟨h,iw⟩,ai⟩)))
  rw [List.length_cons] at le
  unfold d at *; omega
 rw [g.flip] at lo
 have l := low x hx
 change m+2 ≤ A.length at l
 change A.length≤m+3
 apply Classical.byContradiction; intro hn
 have mul := Nat.mul_le_mul_left (m+1) (show m+4 ≤ A.length by omega)
 simp only [Nat.mul_succ,Nat.succ_mul] at len mul lo
 omega


def short (g : Graph) (S T : V) (m x : Nat) := decide (g.d x (S++T)=m+1)
def q (g : Graph) (S T : V) (m : Nat) := (S.filter (short g S T m)).length
def t (g : Graph) (S T : V) (m : Nat) :=
 (T.filter (fun x => decide (g.d x (S++T)=m+3))).length
namespace Source
variable (s : Source g S T m)
include s
theorem blockCap {x : Nat} (hx : x ∈ S) : g.d x T ≤ m+1 := by
 have b := s.toFrame.bound (F:=[]) hx (by simp) (by simp) (by simp)
 by_cases h : m+2 ≤ g.d x T
 · have r:=Nat.mul_le_mul_left (m+1) h
   simp only [Nat.succ_mul,Nat.mul_succ] at r b
   omega
 · omega
theorem high {x : Nat} (hx : x ∈ S) (n : ¬ short g S T m x) :
 g.d x T=m+1 ∧ 0<g.d x S := by
 have a:=s.inside x hx
 have b:=s.blockCap hx
 have c:=g.one s.ns (s.mat x hx)
 simp [short,g.add] at n
 rw [g.add] at a
 omega
theorem half : m+3 ≤ 2*q g S T m := by
 let p:=short g S T m
 let L:=S.filter p
 let H:=S.filter fun x => !p x
 have b : H.length ≤ L.length := by
  apply countMatch (fun i j => g.e i j = true) H L (s.ns.filter _)
  · intro x hx
    obtain ⟨sx,n⟩:=List.mem_filter.mp hx
    obtain ⟨big,pos⟩:=s.high sx (by simpa [p] using n)
    obtain ⟨y,sy,e⟩:=g.get pos
    refine ⟨y,List.mem_filter.mpr ⟨sy,?_⟩,e⟩
    apply Classical.byContradiction; intro ny
    exact s.toFrame.large sx (s.toFrame.edgeGap sx sy e) (by omega)
       (Nat.le_of_eq (s.high sy ny).1.symm)
  · intro x hx y hy i hi xi yi
    exact s.mat i (List.mem_filter.mp hi).1 x (List.mem_filter.mp hx).1 y
     (List.mem_filter.mp hy).1 (g.sym xi) (g.sym yi)
 have l : L.length+H.length=S.length := by
  rw [← List.length_append]; exact (List.filter_append_perm p S).length_eq
 have :=s.odd
 rw [s.size] at l
 change m+3 ≤ 2*L.length
 omega
end Source
end Mine

