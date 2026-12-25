import Bounds
namespace Mine
open Graph
set_option linter.unusedVariables false
-- Remove v. S consists of its k=m+2 neighbours, T of all other vertices.
-- g is the induced graph after deletion. The conditions below are on g alone.
structure Source (g : Graph) (S T : V) (m : Nat)  : Prop extends Frame g S T m where
 inside : ∀ x ∈ S, m+1 ≤ g.d x (S++T)
 mat : ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, g.e x a → g.e x b → a=b

variable {g h : Graph} {S T : V} {m : Nat}
structure Repair (g h : Graph) (S T : V) (m : Nat) : Prop where
 free : Free h (S++T)
 grow : ∀ x ∈ S++T, ∀ y ∈ S++T, g.e x y → h.e x y
 low : ∀ x ∈ S++T, m+2 ≤ h.d x (S++T)

namespace Source
variable (s : Source g S T m)
include s
theorem isolated : ∃ x ∈ S, ∀ y ∈ S, ¬g.e x y := by
 apply g.iso S s.ns _ s.mat
 rw [s.size]; have := s.odd; omega

theorem floor {x : Nat} (hx : x ∈ S) : m ≤ g.d x T := by
 have l := s.inside x hx
 rw [g.add] at l
 have u := g.one s.ns (s.mat x hx)
 omega

theorem exactBlock {x : Nat} (hx : x ∈ S) (a : ∀ y ∈ S, ¬g.e x y) :
 g.d x T = m+1 := by
 have l := s.inside x hx
 rw [g.add] at l
 have z : g.d x S=0 := by
  apply Classical.byContradiction; intro hn
  obtain ⟨y,hy,e⟩ := g.get (show 0<g.d x S by omega)
  exact a y hy e
 have b := s.toFrame.bound (F:=[]) hx (by simp) (by simp) (by simp)
 by_cases t : g.d x T ≥ m+2
 · have r:=Nat.mul_le_mul_left (m+1) t
   simp only [Nat.succ_mul,Nat.mul_succ] at r b
   omega
 · omega
theorem reg (r : Repair g h S T m) {x : Nat} (hx : x ∈ S++T) :
 h.d x (S++T)=m+2 := by
 have n := s.total
 apply regular s.nd _ r.free r.low x hx
 rw [List.length_append,Nat.add_comm S.length]
 exact n

theorem same (r : Repair g h S T m) {x y : Nat} (hx : x ∈ T) (hy : y ∈ S++T)
 (e : h.e x y) : g.e x y := by
 apply Classical.byContradiction; intro hn
 have w : x ∈ S++T := by simp [hx]
 have sub : y::g.N x (S++T) ⊆ h.N x (S++T) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|a
  · exact h.mem.mpr ⟨hy,e⟩
  obtain ⟨hw,gi⟩ := g.mem.mp a
  exact h.mem.mpr ⟨hw,r.grow x w i hw gi⟩
 have nd := List.nodup_cons.mpr (And.intro (show y ∉ g.N x (S++T) by simp [hn]) (g.nd s.nd x))
 have b:=nd.length_le_of_subset sub
 rw [List.length_cons] at b
 have l := s.low x hx
 have u := s.reg r w
 unfold d at l u; omega

theorem unchanged (r : Repair g h S T m) {x : Nat} (hx : x ∈ S) :
 h.d x T = g.d x T := by
 unfold d N
 congr 1
 apply List.filter_congr
 intro y hy
 exact Bool.eq_iff_iff.mpr ⟨fun e => g.sym (s.same r hy (by simp [hx]) (h.sym e)),
    r.grow x (by simp [hx]) y (by simp [hy])⟩

theorem frameH (r : Repair g h S T m) : Frame h S T m := by
 refine ⟨s.nd,s.size,s.total,s.odd,r.free,?_,fun a ha => r.low a (by simp [ha])⟩
 intro a ha
 have sub : h.N a S ⊆ g.N a S := by
  intro i hi
  obtain ⟨hw,gi⟩ := h.mem.mp hi
  exact g.mem.mpr ⟨hw,s.same r ha (by simp [hw]) gi⟩
 exact Nat.le_trans ((h.nd s.ns a).length_le_of_subset sub) (s.ext a ha)
end Source
end Mine

