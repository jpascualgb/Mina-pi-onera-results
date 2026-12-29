import Match
namespace Mine
open Graph
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {g f : Graph} {S T : V} {x y z : Nat}
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s

include r
theorem forceAdd (hx : x ∈ S) (hy : y ∈ S) (xy : g.e x y)
 (high : ¬short g S T 7 x) (zero : cost g f S T x=0) :
 0 < (diff f g).d y S := by
 have b:=(s.high hx high).1
 have ny : short g S T 7 y := by
  apply Classical.byContradiction;intro n
  exact s.toFrame.large hx (s.toFrame.edgeGap hx hy xy) (by omega)
    (Nat.le_of_eq (s.high hy n).1.symm)
 simp [short] at ny
 have need:=bal g f y (S++T)
 rw [ny,s.freg r (by simp [hy]),(diff f g).add] at need
 apply Classical.byContradiction;intro no
 obtain ⟨u,hu,e⟩:=(diff f g).get (show 0<(diff f g).d y T by omega)
 obtain ⟨yu,n⟩:=de.mp e
 have existsI : ∃ i ∈ g.N x T, g.e i u := by
  apply Classical.byContradiction;intro neg
  have cap:=s.toFrame.bound hx (F:=u::g.N y T)
    (List.nodup_cons.mpr ⟨by simp [n],g.nd s.nt y⟩)
    (by intro j hj;rcases List.mem_cons.mp hj with rfl|a;assumption;exact (g.mem.mp a).1)
    (by
     intro j hj i hi edge
     rcases List.mem_cons.mp hj with rfl|j'
     · exact neg ⟨i,hi,edge⟩
     · exact s.toFrame.edgeGap hx hy xy i hi _ j' edge)
  have l:=s.floor hy
  rw [List.length_cons] at cap
  change _ + (g.d y T+1) ≤ _ at cap
  omega
 obtain ⟨i,hi,iu⟩:=existsI
 obtain ⟨it,xi⟩:=g.mem.mp hi
 unfold cost at zero
 have keep {a : Nat} {W : V} (ha : a ∈ W) (xa : g.e x a) (z : (diff g f).d x W=0) : f.e x a := by
  apply Classical.byContradiction;intro neg
  have h:=(diff g f).pos ha (de.mpr ⟨xa,neg⟩)
  omega
 have fi : f.e i u := by
  apply Classical.byContradiction;intro neg
  have p:=(diff g f).pos hu (de.mpr ⟨iu,neg⟩)
  have le:=smSub (A:=[i]) (by simp) (B:=g.N x T)
    (by intro a ha;simp at ha;exact ha.symm ▸ hi) (fun j => (diff g f).d j T)
  change _ ≤ (diff g f).E (g.N x T) T at le
  simp [sm] at le;omega
 have eq:=r.free x (by simp [hx]) u (by simp [hu]) (by intro eq;subst u;exact s.sep hx hu)
   y (by simp [hy]) i (by simp [it]) (keep hy xy (by omega)) (f.sym yu)
   (keep it xi (by omega)) (f.sym fi)
 exact s.sep hy (eq.symm ▸ it)
end Source
end Mine
