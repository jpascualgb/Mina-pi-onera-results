import Context
namespace Mine
open Graph
variable {g : Graph} {S T : V} {m : Nat}
namespace Frame
variable (f : Frame g S T m)
include f
theorem triple {x y z : Nat} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
 (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
 (gy : Gap g T x y) (gz : Gap g T x z)
 (lx : g.d x T = m) (ly : g.d y T = m) (lz : g.d z T = m) {w : Nat} (hw : w ∈ S) (lw : g.d w T = m+1) : False := by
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
 have missing : ∃ j ∈ g.N w T, ∀ a ∈ g.N x T, ¬g.e a j := by
  apply Classical.byContradiction; intro no
  have b := g.lower (A:=g.N w T) (B:=g.N x T) (r:=1) (by
   intro j hj
   apply Classical.byContradiction; intro neg
   exact no ⟨j,hj,fun a ha e => neg (g.pos ha (g.sym e))⟩)
  rw [g.flip,Nat.one_mul] at b
  have u := g.upper (A:=g.N x T) (B:=g.N w T)
   (fun a ha => g.one (g.nd f.nt w) (f.singleton hw (g.mem.mp ha).1))
  unfold d at lx lw
  omega
 obtain ⟨j,hj,missj⟩ := missing
 have wne (t : Nat) (lt : g.d t T = m) : w ≠ t := by intro e; subst t; omega
 have nj : j ∉ F := by
  intro mem
  rcases List.mem_cons.mp mem with e|mem
  · exact f.separate hw hx (wne x lx) j hj (e.symm ▸ hi)
  rcases List.mem_append.mp mem with l|l
  · exact f.separate hw hy (wne y ly) j hj l
  · exact f.separate hw hz (wne z lz) j hj l
 have r := f.bound hx (F:=j::F) (List.nodup_cons.mpr ⟨nj,nf⟩)
  (by intro b hb; rcases List.mem_cons.mp hb with rfl|hb; exact (g.mem.mp hj).1; exact sub hb)
  (by intro b hb; rcases List.mem_cons.mp hb with rfl|hb; exact missj; exact avoid b hb)
 rw [lx,Nat.succ_mul] at r
 unfold F at r
 simp only [List.length_cons,List.length_append] at r
 unfold d at ly lz
 omega
end Frame
namespace Source
variable (s : Source g S T m)
include s
theorem smallPair {x y : Nat} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y)
 (ne : ¬g.e x y) (gap : Gap g T x y) (lx : g.d x T=m) : False := by
 have a := s.inside x hx
 rw [g.add] at a
 obtain ⟨z,hz,xz⟩ := g.get (show 0<g.d x S by omega)
 have yz : y ≠ z := by intro eq; subst z; exact ne xz
 have gz := s.toFrame.edgeGap hx hz xz
 have ly := s.floor hy
 have lz := s.floor hz
 by_cases p : m+1 ≤ g.d y T
 · exact s.toFrame.small hx hy hz xy (g.ne xz) yz gap gz lx p lz
 by_cases q : m+1 ≤ g.d z T
 · exact s.toFrame.small hx hz hy (g.ne xz) xy (Ne.symm yz) gz gap lx q ly
 obtain ⟨w,hw,iso⟩ := s.isolated
 exact s.toFrame.triple hx hy hz xy (g.ne xz) yz gap gz lx (by omega) (by omega)
  hw (s.exactBlock hw iso)
theorem everyPair {x y : Nat} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y)
 (ne : ¬g.e x y) : ¬Gap g T x y := by
 intro gap
 have a := s.floor hx
 have b := s.floor hy
 by_cases p : g.d x T=m
 · exact s.smallPair hx hy xy ne gap p
 by_cases q : g.d y T=m
 · exact s.smallPair hy hx (Ne.symm xy) (fun e => ne (g.sym e)) gap.rev q
 exact s.toFrame.large hx gap (by omega) (by omega)
end Source
#print axioms Source.everyPair
end Mine

