import Match
namespace Mine
open Graph
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {g f : Graph} {S T : V} {x y z : Nat}
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s

theorem tagged (hx : x ∈ S) (hy : y ∈ S) (xy : x≠y)
 (n : ¬g.e x y) (a : tag g S T x) :
 2 ≤ g.E (g.N x T) (g.N y T) := by
 obtain ⟨z,hz,h⟩:=List.any_eq_true.mp a
 obtain ⟨xz,high⟩:=Bool.and_eq_true_iff.mp h
 have big:=(s.high hz (by simpa using high)).1
 have gap:=s.apart hx hz xz
 have xz':=g.ne xz
 have yz : y≠z := by intro e;subst z;contradiction
 have b:=s.shortage hx [x,y,z] (by simp [xy,xz',yz])
  (by intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> assumption)
 have lx:=s.floor hx
 have ly:=s.floor hy
 have u:=s.maxCross hx hx
 have even:=twice g (g.N x T)
 simp only [sm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,gap] at b
 by_cases l : g.d y T=7
 · obtain ⟨w,hw,iso⟩:=s.isolated
   have large:=s.exactBlock hw iso
   have wx : w≠x := by intro e;subst w;exact iso z hz xz
   have wy : w≠y := by intro e;subst w;omega
   have wz : w≠z := by intro e;subst w;exact iso x hx (g.sym xz)
   have b':=s.shortage hx [w,x,y,z] (by simp [xy,xz',yz,wx,wy,wz])
    (by intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> assumption)
   have m:=s.maxCross hx hw
   simp only [sm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,gap] at b'
   omega
 omega
include r
theorem pairPay (hx : x ∈ S) (hy : y ∈ S) (e : (diff f g).e x y) :
 (if tag g S T x then 2 else 1) + (if tag g S T y then 2 else 1) ≤
 cost g f S T x + cost g f S T y := by
 obtain ⟨xy,n⟩:=de.mp e
 have c:=s.chargePair r hx hy xy
 have pos : 0 < g.E (g.N x T) (g.N y T) := by
  apply Classical.byContradiction;intro no
  apply s.everyPair hx hy (f.ne xy) n
  intro i hi j hj ij
  have b:=smSub (A:=[i]) (by simp) (B:=g.N x T)
    (by intro a ha;simp at ha;exact ha.symm ▸ hi) (fun u => g.d u (g.N y T))
  have p:=g.pos hj ij
  change _ ≤ g.E (g.N x T) (g.N y T) at b
  simp [sm] at b;exact no (Nat.lt_of_lt_of_le p b)
 split
 · next a => have :=s.tagged hx hy (f.ne xy) n a; split <;> omega
 split
 · next a =>
    have b:=s.tagged hy hx (f.ne (f.sym xy)) (fun e => n (g.sym e)) a
    rw [g.flip] at b;omega
 omega
end Source
end Mine
