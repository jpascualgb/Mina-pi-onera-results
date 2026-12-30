import BridgeEightG

namespace Mine
open Graph

private theorem eqThirdH08 (g : Graph) {x a b : Nat} {U : V}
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

private theorem partsThird (U : V) (p : Nat → Bool) :
    (U.filter p).length + (U.filter (fun t => !(p t))).length = U.length := by
  induction U with
  | nil => simp
  | cons a U ih => cases h : p a <;> simp [h] at ih ⊢ <;> omega

set_option maxHeartbeats 2400000 in
theorem thirdBlockH08 {g f : Graph} {S T : V} {v j : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (js : j ∈ S) (dj : f.d j S = 2) :
    (doublesH03 f S (g.N j T)).length ≤ 3 := by
  let X := doublesH03 f S (S++T)
  let W := zeros85 f S (S++T)
  let B := f.N j T
  let p := fun t => f.d t W == 1
  let bad := B.filter (fun t => !(p t))
  let A := doublesH03 f S B
  let M := diff f g
  have src : Source g S T 7 := sourceOf (m:=7) o
  have jw : j ∈ S++T := List.mem_append.mpr (.inl js)
  have jx : j ∈ X := List.mem_filter.mpr ⟨jw,beq_iff_eq.mpr dj⟩
  have inS {i : Nat} (hi : i ∈ S) : i ∈ S++T := List.mem_append.mpr (.inl hi)
  have inT {i : Nat} (hi : i ∈ T) : i ∈ S++T := List.mem_append.mpr (.inr hi)
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨_,tot,casesX⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  have wl : W.length ≤ 8 := by unfold W; omega
  obtain ⟨seven,cnt,reach,_⟩ := goodBlockH08 o free low four j jx
  have bl : bad.length ≤ 1 := by
    have z := partsThird B p
    change B.length = 7 at seven
    change 14 ≤ W.length + (B.filter p).length at cnt
    unfold bad
    omega
  have equiv {t u : Nat} (tb : t ∈ B) (us : u ∈ S)
      (ju : f.e j u) (tu : f.e t u) : g.e j u := by
    obtain ⟨tt,jt⟩ := f.mem.mp tb
    apply Classical.byContradiction
    intro n
    have m : M.e j u := de.mpr ⟨ju,n⟩
    have a : g.e j t := by
      apply Classical.byContradiction
      intro h
      have e := eqThirdH08 M (bd j jw).1 (inS us) (inT tt) m (de.mpr ⟨jt,h⟩)
      exact src.sep us (e.symm ▸ tt)
    have c : g.e u t := by
      apply Classical.byContradiction
      intro h
      have e := eqThirdH08 M (bd u (inS us)).1 jw (inT tt) (M.sym m) (de.mpr ⟨f.sym tu,h⟩)
      exact src.sep js (e.symm ▸ tt)
    exact f.ne ju (eqThirdH08 g (src.ext t tt) js us (g.sym a) (g.sym c))
  have bn : B.Nodup := f.nd src.nt j
  have an : A.Nodup := bn.filter _
  have sub : A ⊆ B := fun _ h => (List.mem_filter.mp h).1
  have goodBound : (A.filter p).length ≤ (g.N j S ++ bad).length := by
    apply countMatch (fun t u => f.e t u = true ∧ f.e j u = true) _ _ (an.filter p)
    · intro t ht
      obtain ⟨ta,pt⟩ := List.mem_filter.mp ht
      have tb := sub ta
      have tt := (f.mem.mp tb).1
      have tx : t ∈ X := List.mem_filter.mpr ⟨inT tt,(List.mem_filter.mp ta).2⟩
      obtain ⟨u,wu,ju,tu⟩ := (reach t tb (beq_iff_eq.mp pt)).2 j js
      refine ⟨u,?_,tu,ju⟩
      apply List.mem_append.mpr
      rcases List.mem_append.mp wu with us|ut
      · exact .inl (g.mem.mpr ⟨us,equiv tb us ju tu⟩)
      · have ub : u ∈ B := f.mem.mpr ⟨ut,ju⟩
        have np : f.d u W ≠ 1 := by
          intro h
          have one := (reach u ub h).1
          have e := eqThirdH08 f (Nat.le_of_eq one) jx tx (f.sym ju) (f.sym tu)
          exact src.sep js (e.symm ▸ tt)
        exact .inr (List.mem_filter.mpr ⟨ub,by simp [p,np]⟩)
    · intro t ht y hy u hu a b
      have wu : u ∈ S++T := by
        rcases List.mem_append.mp hu with left|right
        · exact inS (g.mem.mp left).1
        · exact inT (f.mem.mp (List.mem_filter.mp right).1).1
      obtain ⟨tt,jt⟩ := f.mem.mp (sub (List.mem_filter.mp ht).1)
      obtain ⟨yt,jy⟩ := f.mem.mp (sub (List.mem_filter.mp hy).1)
      exact free j jw u wu (f.ne a.2) t (inT tt) y (inT yt) jt (f.sym a.1) jy (f.sym b.1)
  have badBound : (A.filter (fun t => !(p t))).length ≤ bad.length := by
    have n : (A.filter (fun t => !(p t))).Nodup := an.filter _
    apply n.length_le_of_subset
    intro t ht
    obtain ⟨ta,nt⟩ := List.mem_filter.mp ht
    exact List.mem_filter.mpr ⟨sub ta,nt⟩
  have small : (g.N j S).length ≤ 1 := g.one src.ns (src.mat j js)
  have old : (doublesH03 f S (g.N j T)).length ≤ A.length := by
    have nd : (doublesH03 f S (g.N j T)).Nodup := (g.nd src.nt j).filter _
    apply nd.length_le_of_subset
    intro t ht
    obtain ⟨bt,d2⟩ := List.mem_filter.mp ht
    obtain ⟨tt,jt⟩ := g.mem.mp bt
    have keep : f.e j t := by
      apply Classical.byContradiction
      intro n
      have q := (diff g f).pos (inT tt) (de.mpr ⟨jt,n⟩)
      have z : (diff g f).d j (S++T) = 0 := nb j js
      rw [z] at q
      omega
    exact List.mem_filter.mpr ⟨f.mem.mpr ⟨tt,keep⟩,d2⟩
  rw [List.length_append] at goodBound
  have z := partsThird A p
  omega
end Mine
