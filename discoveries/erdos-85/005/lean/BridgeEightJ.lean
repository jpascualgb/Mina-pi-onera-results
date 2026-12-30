import BridgeEightG

namespace Mine
open Graph

private theorem atMostH08I (g : Graph) {x a b : Nat} {U : V}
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

-- In the eight case, j is the isolated member of S with a new internal edge.
set_option maxHeartbeats 1400000 in
theorem chargedH08I {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4) :
    let X := doublesH03 f S (S++T)
    X.length = 9 ∨ (∃ j ∈ S, j ∉ X ∧ 0 < (diff f g).d j S) →
    ∀ s ∈ S, ∀ t ∈ T, (diff f g).e s t → t ∈ X := by
  intro X mode s hs t ht et
  have src : Source g S T 7 := sourceOf (m:=7) o
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨_,_,n⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  let M := diff f g
  have inc : X ⊆ S++T := fun _ h => (List.mem_filter.mp h).1
  have nd : X.Nodup := src.nd.filter _
  have cost (U : V) (nu : U.Nodup) (su : U ⊆ S++T)
      (paid : ∀ a ∈ U, 0 < M.d a S) : U.length ≤ 9 := by
    have le := countMatch (fun a z => M.e a z = true) U S nu
      (fun a ha => M.get (paid a ha)) (by
        intro a ha b hb z hz za zb
        exact atMostH08I M (bd z (List.mem_append.mpr (.inl hz))).1
          (su ha) (su hb) (M.sym za) (M.sym zb))
    have size := o.degree
    omega
  have pay (a : Nat) (ha : a ∈ X) : 0 < M.d a S := by
    have wa := inc ha
    have old : g.d a S ≤ 1 := by
      rcases List.mem_append.mp wa with l|r
      · exact g.one src.ns (src.mat a l)
      · exact src.ext a r
    have two : f.d a S = 2 := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have eq : g.d a S + M.d a S = f.d a S + (diff g f).d a S := bal g f a S
    omega
  apply Classical.byContradiction
  intro no
  have sub : t::X ⊆ S++T := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|u
    · exact List.mem_append.mpr (.inr ht)
    · exact inc u
  have ndt : (t::X).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
  have payt : ∀ a ∈ t::X, 0 < M.d a S := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|u
    · exact M.pos hs (M.sym et)
    · exact pay a u
  rcases mode with nine|⟨j,hj,outside,pj⟩
  · have c := cost _ ndt sub payt
    rw [List.length_cons,nine] at c
    omega
  · have ne : j ≠ t := fun eq => src.sep hj (eq.symm ▸ ht)
    have nj : j ∉ t::X := by simp [ne, outside]
    have c := cost (j::t::X) (List.nodup_cons.mpr ⟨nj,ndt⟩) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|u
      · exact List.mem_append.mpr (.inl hj)
      · exact sub u) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|u
      · exact pj
      · exact payt a u)
    simp only [List.length_cons] at c
    unfold X at c
    omega

set_option maxHeartbeats 1400000 in
theorem outsideH08I {g f : Graph} {S T : V} {v b s : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (bs : b ∈ S) (ss : s ∈ S) :
    let X := doublesH03 f S (S++T)
    let W := zeros85 f S (S++T)
    let B := (f.N b T).filter (fun t => f.d t W == 1)
    b ∈ X →
    (X.length = 9 ∨ (∃ j ∈ S, j ∉ X ∧ 0 < (diff f g).d j S)) →
    (∀ t ∈ B, ∀ a ∈ S, f.e t a → ¬f.e s a) →
    B.length + (doublesH03 f S (g.N s T)).length ≤ g.d s T := by
  intro X W B bx mode avoid
  have src : Source g S T 7 := sourceOf (m:=7) o
  have pay := chargedH08I o free low four mode
  obtain ⟨_,_,good,_⟩ := goodBlockH08 o free low four b bx
  let R := (g.N s T).filter (fun u => !(f.d u S == 2))
  have bn : B.Nodup := (f.nd src.nt b).filter _
  have atB {t : Nat} (h : t ∈ B) : t ∈ f.N b T := (List.mem_filter.mp h).1
  have embed {t : Nat} (h : t ∈ T) : t ∈ S++T := List.mem_append.mpr (.inr h)
  have le : B.length ≤ R.length := by
    apply countMatch (fun t u => f.e t u = true) _ _ bn
    · intro t ht
      obtain ⟨one,reach⟩ := good t (atB ht) (beq_iff_eq.mp (List.mem_filter.mp ht).2)
      obtain ⟨u,wu,su,tu⟩ := reach s ss
      have ut := (List.mem_append.mp wu).resolve_left (fun h => avoid t ht u h tu su)
      have nx : u ∉ X := by
        intro ux
        have e := atMostH08I f (Nat.le_of_eq one) bx ux (f.sym (f.mem.mp (atB ht)).2) tu
        subst u
        exact src.sep bs ut
      have old : g.e s u := by
        apply Classical.byContradiction
        intro h
        exact nx (pay s ss u ut (de.mpr ⟨su,h⟩))
      have neq : f.d u S ≠ 2 := fun h => nx (List.mem_filter.mpr ⟨wu,beq_iff_eq.mpr h⟩)
      exact ⟨u,List.mem_filter.mpr ⟨g.mem.mpr ⟨ut,old⟩,by simp [neq]⟩,tu⟩
    · intro t ht y hy u hu tu yu
      have ut := (g.mem.mp (List.mem_filter.mp hu).1).1
      obtain ⟨tt,bt⟩ := f.mem.mp (atB ht)
      obtain ⟨yt,by0⟩ := f.mem.mp (atB hy)
      exact free b (List.mem_append.mpr (.inl bs)) u (embed ut)
        (fun e => src.sep bs (e.symm ▸ ut)) t (embed tt) y (embed yt)
        bt (f.sym tu) by0 (f.sym yu)
  have part (L : V) :
      (L.filter (fun u => !(f.d u S == 2))).length + (doublesH03 f S L).length = L.length := by
    induction L with
    | nil => simp [doublesH03]
    | cons a L ih =>
      by_cases h : f.d a S = 2 <;> simp [doublesH03,h] at ih ⊢ <;> omega
  have eq := part (g.N s T)
  unfold R at le
  unfold d
  omega
end Mine
