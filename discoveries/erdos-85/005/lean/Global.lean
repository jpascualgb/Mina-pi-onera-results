import Context
namespace Mine
open Graph
variable {g h : Graph} {S T : V} {m : Nat}
-- The global structural criterion. Instead of summing over all blocks,
-- propagate the constraint from a block to its two neighbours.
theorem twoRegular (f : Frame h S T m)
 (reg : ∀ x ∈ S, h.d x (S++T)=m+2) (max : ∀ x ∈ S, h.d x S ≤ 2) :
 ∀ x ∈ S, h.d x S=2 := by
 intro x hx
 have level (y : Nat) (hy : y ∈ S) : h.d y S + h.d y T = m+2 := by
  rw [← h.add]; exact reg y hy
 have a := level x hx
 have b := max x hx
 apply Classical.byContradiction; intro hn
 have big : m+1 ≤ h.d x T := by omega
 have pos : 0 < h.d x S := by
  by_cases z : h.d x S=0
  · have c := f.bound (F:=[]) hx (by simp) (by simp) (by simp)
    rw [show h.d x T=m+2 by omega] at c
    simp only [Nat.succ_mul,Nat.mul_succ] at c
    omega
  · omega
 obtain ⟨y,hy,xy⟩ := h.get pos
 have gap := f.edgeGap hx hy xy
 have ay := level y hy
 have by' := max y hy
 have ly : h.d y T=m := by
  by_cases p : m+1 ≤ h.d y T
  · exact False.elim (f.large hx gap big p)
  · omega
 have more : ∃ z ∈ S, z ≠ x ∧ h.e y z := by
  apply Classical.byContradiction; intro no
  have sub : h.N y S ⊆ [x] := by
   intro i hi
   obtain ⟨hi,yi⟩ := h.mem.mp hi
   by_cases eq : i=x
   · simp [eq]
   · exact False.elim (no ⟨i,hi,eq,yi⟩)
  have l := (h.nd f.ns y).length_le_of_subset sub
  change h.d y S ≤ 1 at l
  omega
 obtain ⟨z,hz,zx,yz⟩ := more
 have az := level z hz
 have bz := max z hz
 exact f.small hy hx hz (Ne.symm (h.ne xy)) (h.ne yz) (Ne.symm zx)
    gap.rev (f.edgeGap hy hz yz) ly big (by omega)

theorem Source.globalProof (s : Source g S T m) : ¬Repair g h S T m := by
 intro r
 have reg (x : Nat) (hx : x ∈ S) : h.d x (S++T)=m+2 := s.reg r (by simp [hx])
 have bound (x : Nat) (hx : x ∈ S) : h.d x S ≤ 2 := by
  have l := s.floor hx
  have a := reg x hx
  rw [h.add,s.unchanged r hx] at a
  omega
 obtain ⟨x,hx,iso⟩ := s.isolated
 have a := reg x hx
 rw [h.add,s.unchanged r hx,s.exactBlock hx iso,twoRegular (s.frameH r) reg bound x hx] at a
 omega
#print axioms twoRegular
#print axioms Source.globalProof
end Mine

