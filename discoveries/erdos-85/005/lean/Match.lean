import Capacity
namespace Mine
open Graph
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {g f : Graph} {S T : V} {x y z : Nat}

def tag (g : Graph) (S T : V) (x : Nat) :=
 S.any (fun z => g.e x z && !(short g S T 7 z))
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s

theorem hasPartner (hx : x ∈ S) (l : g.d x T = 7) : ∃ z ∈ S, g.e x z := by
 have b:=s.inside x hx
 rw [g.add] at b
 exact g.get (by omega)
theorem twoLoss (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (ne : y ≠ z) (ny : ¬g.e x y) (nz : ¬g.e x z) :
 loss g T x y + loss g T x z ≤ 9 := by
 have a:=s.floor hx
 by_cases l : g.d x T=7
 · obtain ⟨i,hi,e⟩:=s.hasPartner hx l
   by_cases h : i=y ∨ i=z
   · rcases h with rfl|rfl <;> contradiction
   have b:=s.shortage hx [i,y,z] (by simp [ne,show i≠y from fun u => h (.inl u),show i≠z from fun u => h (.inr u)])
    (by intro j hj;simp at hj;rcases hj with rfl|rfl|rfl <;> assumption)
   have c:=s.apart hx hi e
   have b':=s.floor hi
   simp only [sm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,c] at b ⊢
   omega
 have b:=s.shortage hx [y,z] (by simp [ne]) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> assumption)
 simp [sm] at b;omega
include r
theorem maxTwo (d : edges (diff g f) (S++T) ≤ 2) (hx : x ∈ S) (hy : y ∈ S)
 (e : (diff f g).e x y) : g.E (g.N x T) (g.N y T) ≤ 2 := by
 have c:=s.chargePair r hx hy (de.mp e).1
 have b:=s.smallcost d (A:=[x,y]) (by simp [(diff f g).ne e]) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> assumption)
 simp [sm] at b;omega
theorem matching (d : edges (diff g f) (S++T) ≤ 2) (hx : x ∈ S) :
 (diff f g).d x S ≤ 1 := by
 apply (diff f g).one s.ns
 intro y hy z hz a b
 apply Classical.byContradiction;intro n
 have u:=s.maxTwo r d hx hy a
 have v:=s.maxTwo r d hx hz b
 have l:=s.twoLoss hx hy hz n (de.mp a).2 (de.mp b).2
 have ly:=s.floor hy
 have lz:=s.floor hz
 unfold loss at l;omega
theorem lowEnd (d : edges (diff g f) (S++T) ≤ 2) (hx : x ∈ S) (hy : y ∈ S)
 (e : (diff f g).e x y) : short g S T 7 x := by
 apply Classical.byContradiction; intro n
 obtain ⟨big,p⟩:=s.high hx n
 obtain ⟨z,hz,xz⟩:=g.get p
 have ne : z≠y := by intro eq;subst z;exact (de.mp e).2 xz
 have b:=s.shortage hx [z,y] (by simp [ne]) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> assumption)
 have a:=s.apart hx hz xz
 have ly:=s.floor hy
 have lz:=s.floor hz
 have u:=s.maxTwo r d hx hy e
 simp [sm,loss,a] at b;omega
end Source
end Mine
