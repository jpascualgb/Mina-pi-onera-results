import BridgeEightK
import BridgeEightU
import BridgeEightW
namespace Mine
open Graph

private theorem onlyX (g : Graph) {x a b : Nat} {U : V}
    (h : g.d x U ≤ 1) (ha : a ∈ U) (hb : b ∈ U)
    (ea : g.e x a) (eb : g.e x b) : a = b := by
  have i := g.mem.mpr ⟨ha,ea⟩
  have j := g.mem.mpr ⟨hb,eb⟩
  unfold Graph.d at h
  generalize g.N x U = l at h i j
  cases l with
  | nil => cases i
  | cons y l =>
    cases l with
    | nil => simp at i j; exact i.trans j.symm
    | cons => simp only [List.length_cons] at h; omega

set_option maxHeartbeats 4500000 in
theorem saturationLastH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (eight : (doublesH03 f S (S++T)).length = 8)
    (ne : doublesH03 f S S ≠ []) :
    let A := doublesH03 f S (S++T)
    let M := diff f g
    ∃ w ∈ S, ∃ i ∈ S, w ∉ A ∧ i ∈ A ∧ M.e i w ∧
      (∀ y ∈ S, ¬g.e w y) ∧ (∀ s ∈ S, g.d s (S++T) = 8) ∧
      (∀ s ∈ S, s ≠ w → ∃ u ∈ S, g.e s u) := by
  intro A M
  have src : Source g S T 7 := sourceOf (m:=7) o
  have tgt : Target f S T 7 := ⟨free,low⟩
  have sw {s : Nat} (h : s ∈ S) : s ∈ S++T := List.mem_append.mpr (.inl h)
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨r,sr,ra,_,j,sj,rj,_,_,_,_,_,only,_⟩ :=
    selectBlockH08 o free low four (.inr ne)
  have pay (w : Nat) (ws : w ∈ S) (off : ∀ y ∈ S, ¬g.e w y) :
      w ∉ A ∧ 0 < M.d w S := by
    have pos : 0 < f.d w S := by
      by_cases h : 0 < f.d w S
      · exact h
      have ww : w ∈ zeros85 f S (S++T) := List.mem_filter.mpr ⟨sw ws,by simp [show f.d w S = 0 by omega]⟩
      obtain ⟨t,tt,wt,it⟩ := (balanceEight o free low four eight).2.1 w ww r ra
      rcases only t (f.mem.mpr ⟨tt,it⟩) w ws (f.sym wt) with wi|⟨wj,_⟩
      · subst w
        have two : f.d r S = 2 := eq_of_beq (List.mem_filter.mp ra).2
        omega
      · subst w; exact (off r sr (g.sym rj)).elim
    obtain ⟨u,us,wu⟩ := f.get pos
    have m (y : Nat) (ys : y ∈ S) (e : f.e w y) : M.e w y := de.mpr ⟨e,off y ys⟩
    refine ⟨?_,M.pos us (m u us wu)⟩
    intro wa
    have le := f.one (x:=w) src.ns (fun y hy z hz wy wz =>
      onlyX M (bd w (sw ws)).1 (sw hy) (sw hz) (m y hy wy) (m z hz wz))
    have d2 : f.d w S = 2 := eq_of_beq (List.mem_filter.mp wa).2
    omega
  obtain ⟨w,ws,off⟩ := src.isolated
  obtain ⟨wn,pw⟩ := pay w ws off
  have incl : w::A ⊆ S++T := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|u
    · exact sw ws
    · exact (List.mem_filter.mp u).1
  have nd : A.Nodup := src.nd.filter _
  have nw : (w::A).Nodup := List.nodup_cons.mpr ⟨wn,nd⟩
  have paid (x : Nat) (hx : x ∈ w::A) : 0 < M.d x S := by
    rcases List.mem_cons.mp hx with rfl|a
    · exact pw
    obtain ⟨xw,d2⟩ := List.mem_filter.mp a
    have d0 : f.d x S = 2 := eq_of_beq d2
    have small : g.d x S ≤ 1 := by
      rcases List.mem_append.mp xw with h|h
      · exact g.one src.ns (src.mat x h)
      · exact src.ext x h
    have eq := bal g f x S
    unfold M
    omega
  have cover (s : Nat) (ss : s ∈ S) : ∃ t ∈ w::A, M.e s t := by
    apply Classical.byContradiction
    intro no
    have le := countMatch (fun a z => M.e a z = true) (w::A) (S.erase s) nw (by
      intro a ha
      obtain ⟨z,zs,e⟩ := M.get (paid a ha)
      have nz : z ≠ s := by intro h; subst z; exact no ⟨a,ha,M.sym e⟩
      exact ⟨z,src.ns.mem_erase_iff.mpr ⟨nz,zs⟩,e⟩) (by
      intro a ha b hb z hz za zb
      exact onlyX M (bd z (sw (List.mem_of_mem_erase hz))).1
        (incl ha) (incl hb) (M.sym za) (M.sym zb))
    rw [List.length_cons,List.length_erase_of_mem ss,o.degree] at le
    unfold A at le
    omega
  have full (s : Nat) (ss : s ∈ S) : g.d s (S++T) = 8 := by
    obtain ⟨t,ht,e⟩ := cover s ss
    have a := M.pos (incl ht) e
    have b : M.d s (S++T) ≤ 1 := (bd s (sw ss)).1
    have eq : g.d s (S++T) + M.d s (S++T) = f.d s (S++T) + (diff g f).d s (S++T) := bal g f s _
    have nil : (diff g f).d s (S++T) = 0 := nb s ss
    have reg : f.d s (S++T) = 9 := src.freg tgt (sw ss)
    omega
  have unique (s : Nat) (ss : s ∈ S) (h : 0 < M.d s S) : s ∈ w::A := by
    obtain ⟨u,us,e⟩ := M.get h
    obtain ⟨t,ht,l⟩ := cover u us
    have eq := onlyX M (bd u (sw us)).1 (sw ss) (incl ht) (M.sym e) l
    exact eq.symm ▸ ht
  obtain ⟨i,si,wi⟩ := M.get pw
  have ix := (List.mem_cons.mp (unique i si (M.pos ws (M.sym wi)))).resolve_left (M.ne (M.sym wi))
  refine ⟨w,ws,i,si,wn,ix,M.sym wi,off,full,?_⟩
  intro s ss sn
  apply Classical.byContradiction
  intro no
  obtain ⟨an,p⟩ := pay s ss (fun u hu e => no ⟨u,hu,e⟩)
  exact an ((List.mem_cons.mp (unique s ss p)).resolve_left sn)
end Mine
