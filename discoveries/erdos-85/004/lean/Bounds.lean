import Blocks
namespace Mine
open Graph
set_option linter.unusedVariables false
variable {g : Graph} {S T : V} {m : Nat}
def Gap (g : Graph) (T : V) (x y : Nat) :=
 ∀ a ∈ g.N x T, ∀ b ∈ g.N y T, ¬g.e a b
theorem Gap.rev {x y : Nat} (h : Gap g T x y) : Gap g T y x :=
 fun a ha b hb e => h b hb a ha (g.sym e)
namespace Frame
variable (f : Frame g S T m)
include f
theorem edgeGap {x y : Nat} (hx : x ∈ S) (hy : y ∈ S) (edge : g.e x y) :
 Gap g T x y := by
 intro a ha b hb ab
 obtain ⟨at',xa⟩ := g.mem.mp ha
 obtain ⟨bt,yb⟩ := g.mem.mp hb
 have xb : x ≠ b := fun eq => f.sep hx (eq.symm ▸ bt)
 have ya : y ≠ a := fun eq => f.sep hy (eq.symm ▸ at')
 exact ya (f.free x (by simp [hx]) b (by simp [bt]) xb y (by simp [hy]) a
    (by simp [at']) edge (g.sym yb) xa (g.sym ab))

theorem bound {x : Nat} {F : V} (hx : x ∈ S) (nf : F.Nodup) (sub : F ⊆ T)
 (avoid : ∀ b ∈ F, ∀ a ∈ g.N x T, ¬g.e a b) :
 (m+1)*g.d x T + F.length ≤ m*m+3*m+1 := by
 rw [← f.sizeT]
 exact Nat.le_trans (Nat.add_le_add_right (f.inc hx) _)
  (cap f.nt nf sub (fun b hb => g.one (g.nd f.nt x) (f.singleton hx hb)) avoid)

theorem large {x y : Nat} (hx : x ∈ S) (h : Gap g T x y)
 (lx : m+1 ≤ g.d x T) (ly : m+1 ≤ g.d y T) : False := by
 have b := f.bound hx (g.nd f.nt y) (fun {_} ha => (g.mem.mp ha).1)
   (fun a ha i hi => h i hi a ha)
 have r := Nat.mul_le_mul_left (m+1) lx
 change (m+1)*g.d x T + g.d y T ≤ _ at b
 simp only [Nat.succ_mul,Nat.mul_succ] at r b
 omega

theorem small {x y z : Nat} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
 (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
 (gy : Gap g T x y) (gz : Gap g T x z)
 (lx : g.d x T = m) (ly : m+1 ≤ g.d y T) (lz : m ≤ g.d z T) : False := by
 have odd : (g.N x T).length%2=1 := by change g.d x T%2=1; rw [lx,f.odd]
 obtain ⟨i,hi,miss⟩ := g.iso _ (g.nd f.nt x) odd
   (fun b hb => f.singleton hx (g.mem.mp hb).1)
 let F := i::(g.N y T ++ g.N z T)
 have nf : F.Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_append.mpr ⟨g.nd f.nt y,g.nd f.nt z,?_⟩⟩
  · intro hm
    exact (List.mem_append.mp hm).elim (f.separate hx hy xy i hi) (f.separate hx hz xz i hi)
  · intro a ha b hb eq
    subst b
    exact f.separate hy hz yz a ha hb
 have sub : F ⊆ T := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact (g.mem.mp hi).1
  rcases List.mem_append.mp hb with h|h <;> exact (g.mem.mp h).1
 have avoid : ∀ b ∈ F, ∀ a ∈ g.N x T, ¬g.e a b := by
  intro b hb a ha ab
  rcases List.mem_cons.mp hb with rfl|hb
  · exact miss a ha (g.sym ab)
  rcases List.mem_append.mp hb with h|h
  · exact gy a ha b h ab
  · exact gz a ha b h ab
 have r := f.bound hx nf sub avoid
 rw [lx,Nat.succ_mul] at r
 unfold F at r
 rw [List.length_cons,List.length_append] at r
 unfold d at ly lz
 omega
end Frame
end Mine

