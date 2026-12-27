import Parity
namespace Mine
open Graph
variable {g f : Graph} {S T : V} {m k v : Nat}
def edges (g : Graph) : V → Nat
 | [] => 0
 | x::xs => g.d x xs + edges g xs
theorem twice (g : Graph) (W : V) : g.E W W=2*edges g W := by
 induction W with
 | nil => simp [E,edges]
 | cons x l ih =>
  have a : g.E (x::l) (x::l)=g.d x (x::l)+g.E l (x::l) := by simp [E]
  have b : g.d x (x::l)=g.d x l := by simp [d,N,g.irr]
  rw [a,b,g.flip l (x::l)]
  have u : g.E (x::l) l=g.d x l+g.E l l := by simp [E]
  rw [u,ih,edges]; omega
theorem joinE (g : Graph) (S T : V) :
 g.E (S++T) (S++T)=g.E S S+2*g.E S T+g.E T T := by
 rw [ea,g.flip S (S++T),g.flip T (S++T),ea,ea,g.flip T S];omega

namespace Source
variable (s : Source g S T m) (r : Target f S T m)
include s r
theorem bs : q g S T m + (diff g f).E S S + (diff g f).E S T =
 (diff f g).E S S + (diff f g).E S T := by
 suffices aux : ∀ A : V, A ⊆ S → (A.filter (short g S T m)).length +
   (diff g f).E A S + (diff g f).E A T = (diff f g).E A S + (diff f g).E A T from
  aux S (fun _ h => h)
 intro A
 induction A with
 | nil => simp [E]
 | cons x l ih =>
  intro sub
  have hx:=sub (show x ∈ x::l by simp)
  have b:=ih (fun {_} h => sub (List.mem_cons.mpr (.inr h)))
  have a:=s.inside x hx
  have u:=s.blockCap hx
  have c:=g.one s.ns (s.mat x hx)
  have w:=bal g f x (S++T)
  rw [s.freg r (by simp [hx]),(diff f g).add,(diff g f).add,g.add] at w
  rw [g.add] at a
  simp only [E,List.map_cons,List.sum_cons,List.filter_cons,short,decide_eq_true_eq,g.add] at b ⊢
  split <;> (try simp only [List.length_cons]) <;> omega
theorem bt (up : ∀ x ∈ T, g.d x (S++T) ≤ m+3) :
 t g S T m + (diff f g).E T S + (diff f g).E T T =
 (diff g f).E T S + (diff g f).E T T := by
 suffices aux : ∀ A : V, A ⊆ T → (A.filter (fun x => decide (g.d x (S++T)=m+3))).length +
   (diff f g).E A S + (diff f g).E A T = (diff g f).E A S + (diff g f).E A T from
  aux T (fun _ h => h)
 intro A
 induction A with
 | nil => simp [E]
 | cons x l ih =>
  intro sub
  have hx:=sub (show x ∈ x::l by simp)
  have b:=ih (fun {_} h => sub (List.mem_cons.mpr (.inr h)))
  have a:=s.low x hx
  have u:=up x hx
  have w:=bal g f x (S++T)
  rw [s.freg r (by simp [hx]),(diff f g).add,(diff g f).add] at w
  simp only [E,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq] at b ⊢
  split <;> (try simp only [List.length_cons]) <;> omega
end Source

theorem deletionBound (o : Original g v S T (m+2)) (r : Target f S T m) :
 q g S T m + t g S T m ≤ 4 * edges (diff g f) (S++T) ∧
 m+3 ≤ 2*q g S T m := by
 have s:=sourceOf o
 have up (x : Nat) (hx : x ∈ T) : g.d x (S++T) ≤ m+3 := by
  have h:=capDegree o.nd o.size o.free o.low x (by simp [hx])
  have ne : g.e x v = false := Bool.eq_false_iff.mpr (fun e => o.far x hx (g.sym e))
  simpa [d,N,ne] using h
 have a:=s.bs r
 have b:=s.bt r up
 rw [(diff f g).flip T S,(diff g f).flip T S] at b
 have c:=s.charge r
 have d:=twice (diff g f) (S++T)
 rw [joinE] at d
 exact ⟨by omega,s.half⟩

theorem minimumDeletions (o : Original g v S T k)
 (free : Free f (S++T)) (low : ∀ x ∈ S++T, k ≤ f.d x (S++T)) :
 k+1 ≤ 8*edges (diff g f) (S++T) := by
 obtain ⟨m,eq⟩ : ∃ m : Nat, k=m+2 := ⟨k-2, by have := o.lower; omega⟩
 subst k
 obtain ⟨a,b⟩ := deletionBound o (f:=f) ⟨free,low⟩
 omega
#print axioms deletionBound
#print axioms minimumDeletions
end Mine

