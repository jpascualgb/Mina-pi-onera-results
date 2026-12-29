import Context
namespace Mine
open Graph
variable {g h : Graph} {S T : V} {m : Nat}
namespace Source
variable (s : Source g S T m)
include s

-- Every isolated neighbour of v has a three-edge path to every other neighbour.
theorem pathsFromIsolated {x y : Nat} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y)
 (iso : ∀ a ∈ S, ¬g.e x a) : ¬ Gap g T x y := by
 intro gap
 have big := s.exactBlock hx iso
 have ly := s.floor hy
 by_cases p : m+1 ≤ g.d y T
 · exact s.toFrame.large hx gap (by omega) p
 have a := s.inside y hy
 rw [g.add] at a
 obtain ⟨z,hz,yz⟩ := g.get (show 0<g.d y S by omega)
 have xz : x ≠ z := by intro eq; subst z; exact iso y hy (g.sym yz)
 exact s.toFrame.small hy hx hz (Ne.symm xy) (g.ne yz) xz gap.rev
   (s.toFrame.edgeGap hy hz yz) (by omega) (by omega) (s.floor hz)

theorem localProof : ¬Repair g h S T m := by
 intro r
 obtain ⟨x,hx,iso⟩ := s.isolated
 have a:=s.reg r (x:=x) (by simp [hx])
 rw [h.add,s.unchanged r hx,s.exactBlock hx iso] at a
 obtain ⟨y,hy,xy⟩ := h.get (show 0<h.d x S by omega)
 apply s.pathsFromIsolated hx hy (h.ne xy) iso
 intro i hi j hj e
 obtain ⟨it,xi⟩ := g.mem.mp hi
 obtain ⟨jt,yj⟩ := g.mem.mp hj
 apply (s.frameH r).edgeGap hx hy xy i _ j _ (r.grow i (by simp [it]) j (by simp [jt]) e)
 · exact h.mem.mpr ⟨it,r.grow x (by simp [hx]) i (by simp [it]) xi⟩
 · exact h.mem.mpr ⟨jt,r.grow y (by simp [hy]) j (by simp [jt]) yj⟩
end Source
#print axioms Source.localProof
end Mine

