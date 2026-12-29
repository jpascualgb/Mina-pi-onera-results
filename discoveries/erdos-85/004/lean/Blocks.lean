import Base
namespace Mine
open Graph
set_option linter.unusedVariables false
abbrev Free (g : Graph) (W : V) :=
 ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ a ∈ W, ∀ b ∈ W,
 g.e x a → g.e y a → g.e x b → g.e y b → a=b
structure Frame (g : Graph) (S T : V) (m : Nat) : Prop where
 nd : (S++T).Nodup
 size : S.length=m+2
 total : T.length+S.length+1=(m+2)*(m+2)
 odd : m%2=1
 free : Free g (S++T)
 ext : ∀ a ∈ T, g.d a S ≤ 1
 low : ∀ a ∈ T, m+2 ≤ g.d a (S++T)
variable {g : Graph} {S T : V} {m : Nat}

theorem cap {A B F : V} (nd : B.Nodup) (nf : F.Nodup) (sub : F ⊆ B)
 (h : ∀ b ∈ B, g.d b A ≤ 1) (zero : ∀ b ∈ F, ∀ a ∈ A, ¬g.e a b) :
 g.E A B + F.length ≤ B.length := by
 rw [g.flip]
 let D := B.filter (fun b => !(F.contains b))
 have n : D.Nodup := nd.filter _
 have bound : g.E B A ≤ D.length := by
  clear sub nd n
  unfold D
  induction B with
  | nil => simp [E]
  | cons x xs ih =>
   have b := h x (by simp)
   have c := ih (fun i hi => h i (by simp [hi]))
   by_cases f : x ∈ F
   · have a : g.d x A = 0 := by
      apply Classical.byContradiction; intro hn
      obtain ⟨y,hy,e⟩ := g.get (show 0 < g.d x A by omega)
      exact zero x f y hy (g.sym e)
     simp [E,a,f] at c ⊢
     exact c
   · simp [E,f] at c ⊢
     omega
 have all : (D++F).Nodup := List.nodup_append.mpr ⟨n,nf,by
   intro i hi j hj eq; subst j; exact (show i ∉ F by simpa using (List.mem_filter.mp hi).2) hj⟩
 have le := all.length_le_of_subset (show D++F ⊆ B from by
   intro i hi; rcases List.mem_append.mp hi with a|a
   · exact (List.mem_filter.mp a).1
   · exact sub a)
 rw [List.length_append] at le; omega

theorem regular {W : V} (nd : W.Nodup) (len : W.length+1=(m+2)*(m+2))
 (free : Free g W) (low : ∀ a ∈ W, m+2 ≤ g.d a W) (x : Nat) (hx : x ∈ W) :
 g.d x W = m+2 := by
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
 change A.length=m+2
 apply Classical.byContradiction; intro hn
 have mul := Nat.mul_le_mul_left (m+1) (show m+3 ≤ A.length by omega)
 simp only [Nat.mul_succ,Nat.succ_mul] at len mul lo
 omega

namespace Frame
variable (f : Frame g S T m)
include f
theorem ns : S.Nodup := (List.nodup_append.mp f.nd).1
theorem nt : T.Nodup := (List.nodup_append.mp f.nd).2.1
theorem sep {x : Nat} (h : x ∈ S) : x ∉ T := fun ht => (List.nodup_append.mp f.nd).2.2 x h x ht rfl
theorem sizeT : T.length = m*m+3*m+1 := by
 have l:= f.total; have s:=f.size
 simp only [Nat.mul_add,Nat.add_mul,Nat.mul_two,Nat.two_mul] at l
 omega
theorem inc {x : Nat} (h : x ∈ S) :
 (m+1)*g.d x T ≤ g.E (g.N x T) T := by
 apply g.lower
 intro a ha
 have hw := (g.mem.mp ha).1
 have l:= f.low a hw
 rw [g.add] at l
 have u:=f.ext a hw
 omega
theorem singleton {x b : Nat} (h : x ∈ S) (hb : b ∈ T) :
 ∀ i ∈ g.N x T, ∀ j ∈ g.N x T, g.e b i → g.e b j → i=j := by
 intro i hi j hj bi bj
 obtain ⟨it,xi⟩ := g.mem.mp hi
 obtain ⟨jt,xj⟩ := g.mem.mp hj
 exact f.free x (by simp [h]) b (by simp [hb]) (by intro eq; subst b; exact f.sep h hb)
   i (by simp [it]) j (by simp [jt]) xi bi xj bj
theorem separate {x y : Nat} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
 ∀ i ∈ g.N x T, i ∉ g.N y T := by
 intro i hi hj
 obtain ⟨it,xi⟩ := g.mem.mp hi
 have yi:=(g.mem.mp hj).2
 have sub : [x,y] ⊆ g.N i S := by
  intro a ha; simp at ha
  rcases ha with rfl|rfl
  · exact g.mem.mpr ⟨hx,g.sym xi⟩
  · exact g.mem.mpr ⟨hy,g.sym yi⟩
 have l := (show [x,y].Nodup by simp [ne]).length_le_of_subset sub
 exact (by have u := f.ext i it; unfold d at u; simp at l; omega)
end Frame
end Mine

