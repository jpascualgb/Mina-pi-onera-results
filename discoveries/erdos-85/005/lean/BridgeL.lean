import BridgeJ
namespace Mine
open Graph TagH03
theorem sharpMarksF {g f : Graph} {W Y : V} {v x : Nat} {p : Nat → Nat → Bool}
    (nd : (v::W).Nodup) (n : (v::W).length = 81)
    (fg : Free g (v::W)) (ff : Free f W)
    (low : ∀ u ∈ v::W, 9 ≤ g.d u (v::W)) (four : edges (diff g f) W = 4)
    (hx : x ∈ W) (sub : Y ⊆ W) (ny : Y.Nodup)
    (gain : ∀ y ∈ Y, (diff f g).e x y)
    (zero : ∀ y ∈ Y, ∀ t ∈ W, g.e y t → f.e y t → g.e v t → False)
    (dir : ∀ a ∈ Y, ∀ b ∈ W, (diff g f).e a b → p a b)
    (link : ∀ a ∈ W, ∀ b ∈ W, (diff g f).e a b → retainedH04T2 g f x a →
      ∀ z ∈ Y, retainedH04T2 g f z b → p a b)
    (Q : List (Nat × Nat))
    (both : ∀ a ∈ W, ∀ t ∈ W, a ≠ x → t ≠ x → (diff g f).e a t →
      p a t → p t a → canonF a t ∈ Q) :
    9 * Y.length + 8 * g.d x (v::W) + (diff g f).d x W ≤
      80 + g.d v Y + Y.length * ((diff g f).d x W) +
      4 + Q.length := by
  let d := diff g f
  let U := (v::W).erase x
  let B := repsF d W
  let J := (d.N x W).map (canonF x)
  let L := d.N x W
  have ox : x ∈ v::W := List.mem_cons_of_mem _ hx
  obtain ⟨ndx,mem,deg⟩ := reindexF (g:=g) nd ox
  have move {y t} (h : t ∈ g.N y (x::U)) : t ∈ g.N y (v::W) :=
    g.mem.mpr ⟨(mem _).mp (g.mem.mp h).1,(g.mem.mp h).2⟩
  have ys : Y ⊆ U := by
    intro y hy
    exact (List.mem_erase_of_ne (Ne.symm ((diff f g).ne (gain y hy)))).mpr
      (List.mem_cons_of_mem _ (sub hy))
  have ch (y t : Nat) : ∃ c, y ∈ Y → t ∈ g.N y (v::W) →
      ChargeH04FR g f W p v x y t c := by
    by_cases h : y ∈ Y ∧ t ∈ g.N y (v::W)
    · obtain ⟨c,hc⟩ := exactCoverageF fg ff hx sub dir link h.1 (gain y h.1) h.2
      exact ⟨c,fun _ _ => hc⟩
    exact ⟨.viaV y,fun a b => False.elim (h ⟨a,b⟩)⟩
  let c := fun y t => Classical.choose (ch y t)
  have hc {y t} (hy : y ∈ Y) (ht : t ∈ g.N y (x::U)) :
      ChargeH04FR g f W p v x y t (c y t) :=
    Classical.choose_spec (ch y t) hy (move ht)
  let A := billH03 g (x::U) Y c
  let R := billH03 g U (g.N x (x::U)) (fun _ => dst)
  let P := U.map dst ++ (g.N v Y).map viaV ++
      (Y.flatMap fun y => L.map (lost y)) ++ B.map cut ++ Q.map dup
  have first : A.Nodup := by
    apply ndBillF ny ndx
    intro y hy t ht z hz s hs eq
    exact incidenceInjectiveH04INJ1 fg ff hx (sub hy) (sub hz)
      (g.mem.mp (move ht)).1 (g.mem.mp (move hs)).1 (gain y hy) (gain z hz)
      (g.mem.mp ht).2 (g.mem.mp hs).2 (projectH04 (hc hy ht)) (projectH04 (hc hz hs)) eq
  let sep (a : TagH03) := a ∈ P ∧ (∀ t, a = dst t → dst t ∉ R) ∧
      (∀ r, a = cut r → awayF x r)
  have bill {a t} (ha : a ∈ W) (ht : t ∈ W) (ax : a ≠ x) (tx : t ≠ x)
      (del : d.e a t) (m : p a t) : sep (orientedH04 p a t) := by
    have away : awayF x (canonF a t) := by
      unfold awayF canonF
      apply decide_eq_true
      change min a t ≠ x ∧ max a t ≠ x
      omega
    unfold orientedH04
    split
    · rename_i h
      have q := both a ha t ht ax tx del m h.2
      exact ⟨List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,q,rfl⟩)),
        by simp,by simp⟩
    · have b : canonF a t ∈ B := repsMemF ha ht del
      refine ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨_,b,rfl⟩)))), by simp,?_⟩
      intro r e
      exact TagH03.cut.inj e ▸ away
  have inside (q) (hq : q ∈ A) : sep q := by
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hq
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    have tag : ChargeH04FR g f W p v x y t q := eq ▸ hc hy ht
    have tx : t ≠ x := fun e => (de.mp (gain y hy)).2 (g.sym (e ▸ (g.mem.mp ht).2))
    cases tag with
    | viaV e gy =>
      subst t
      have m : y ∈ g.N v Y := g.mem.mpr ⟨hy,g.sym gy⟩
      exact ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
        (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨_,m,rfl⟩)))))))),by simp,by simp⟩
    | direct hw del m => exact bill (sub hy) hw (Ne.symm ((diff f g).ne (gain y hy))) tx del m
    | viaZ a hw _ _ ha ga _ del m => exact bill ha hw (Ne.symm (g.ne ga)) tx del m
    | lost a hw gy fy ha ga gt loss _ =>
      have al : a ∈ L := by
        by_cases av : a = v
        · subst a
          exact (zero y hy t hw gy fy gt).elim
        exact d.mem.mpr ⟨(List.mem_cons.mp ha).resolve_left av,
          de.mpr ⟨ga,loss.resolve_left av⟩⟩
      exact ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
        (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,hy,
          List.mem_map.mpr ⟨_,al,rfl⟩⟩)))))),by simp,by simp⟩
    | dst hw _ _ _ no _ =>
      have u : t ∈ U := (List.mem_erase_of_ne tx).mpr (List.mem_cons_of_mem _ hw)
      refine ⟨?_,?_,by simp⟩
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
          (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
            (List.mem_map.mpr ⟨_,u,rfl⟩))))))))
      · intro s e hs
        obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hs
        obtain ⟨b,hb,eb⟩ := List.mem_map.mp hm
        have bt := TagH03.dst.inj (eb.trans e.symm)
        subst b
        exact no ⟨a,(g.mem.mp (move ha)).1,(g.mem.mp ha).2,(g.mem.mp hb).2⟩
  have gn : Free g (x::U) := fun y hy z hz ne a ha b hb =>
    fg y ((mem _).mp hy) z ((mem _).mp hz) ne a ((mem _).mp ha) b ((mem _).mp hb)
  have nj : J.Nodup := ndMapF (d.nd (List.nodup_cons.mp nd).2 x) _ (by
    intro a _ b _ eq
    simp only [canonF,Prod.mk.injEq] at eq
    omega)
  have inc : ∀ a ∈ J, ¬awayF x a := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    by_cases h : x ≤ t
    · simp [awayF,canonF,Nat.min_eq_left h]
    · simp [awayF,canonF,Nat.max_eq_left (show t ≤ x by omega)]
  have allnd := joinRowsF ndx gn nj inc first (fun a h => (inside a h).2)
  have allsub : A ++ R ++ J.map cut ⊆ P := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · rcases List.mem_append.mp h with u|u
      · exact (inside i u).1
      obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp u
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
        (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
          (List.mem_map.mpr ⟨_,(g.mem.mp ht).1,rfl⟩))))))))
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have r : canonF x a ∈ B := repsMemF hx (d.mem.mp ha).1 (d.mem.mp ha).2
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,r,rfl⟩))))
  have ll : L.length = J.length := by
    simp [L,J]
  have z := marksH03 g x v 0 U Y L B J Q c ndx ny
    (by unfold U; rw [List.length_erase_of_mem ox,n]) ((repsLenF d W).trans four) (by simpa using ll)
    ys (fun y hy => by rw [deg]; exact low y ((mem _).mp hy)) allnd allsub
  rw [deg x] at z
  simpa only [J,List.length_map,Graph.d,d,Nat.add_zero] using z


theorem forbidSSSF {g f : Graph} {S T : V} {v x y z : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S ++ T) = 4)
    (xs : x ∈ S) (ys : y ∈ S) (zs : z ∈ S)
    (xy : (diff f g).e x y) (xz : (diff f g).e x z)
    (del : (diff g f).e y z) : False := by
  let W := S++T
  let Y := [y,z]
  let M := diff f g
  let D := diff g f
  have sm {a} (h : a ∈ S) : a ∈ W := List.mem_append.mpr (.inl h)
  have old {a} (h : a ∈ W) : a ∈ v::W := List.mem_cons_of_mem _ h
  have sub : Y ⊆ S := by
    intro a ha
    simp [Y] at ha
    rcases ha with rfl|rfl <;> assumption
  have gain : ∀ a ∈ Y, M.e x a := by
    intro a ha
    simp [Y] at ha
    rcases ha with rfl|rfl <;> assumption
  have pos := M.pos (sm ys) xy
  obtain ⟨deg,eq,cap⟩ := positiveBaseF (x:=x) (e:=1) o free low four (.inl ⟨xs,rfl⟩) pos
  change g.d x (v::W) = 9 at deg
  change M.d x W = D.d x W + 1 at eq
  change M.d x W ≤ 2 at cap
  have cost : D.d x W ≤ 1 := by omega
  have none (a) (ha : a ∈ Y) (t) (ht : t ∈ W) (at' : g.e a t)
      (fa : f.e a t) (vt : g.e v t) : False := by
    have kill (i j) (hi : i ∈ S) (hj : j ∈ S) (ij : D.e i j)
        (it : g.e i t) (ft : f.e i t) : False := by
      have ne : v ≠ i := fun e => (List.nodup_cons.mp o.nd).1 (e.symm ▸ sm hi)
      have jt := o.free v (by simp) i (old (sm hi)) ne j (old (sm hj)) t (old ht)
        (o.near j hj) (de.mp ij).1 vt it
      exact (de.mp ij).2 (jt.symm ▸ ft)
    simp [Y] at ha
    rcases ha with rfl|rfl
    · exact kill _ _ ys zs del at' fa
    · exact kill _ _ zs ys (D.sym del) at' fa
  have noLink (a) (ha : a ∈ W) (i) (hi : i ∈ Y) (xa : g.e x a) (ia : g.e i a) :
      False := sharedNeighborExcludesLinkH04T2 g (v::W) x i v a o.free
        (old (sm xs)) (old (sm (sub hi))) (by simp) (old ha) (M.ne (gain i hi))
        (fun e => (List.nodup_cons.mp o.nd).1 (e ▸ ha))
        (g.sym (o.near x xs)) (g.sym (o.near i (sub hi))) xa ia
  classical
  let p := fun a t => decide (a ∈ Y ∨ (retainedH04T2 g f x a ∧
    ∃ i ∈ Y, retainedH04T2 g f i t))
  have plain (a t) (ha : a ∈ W) (ht : t ∈ W) (m : p a t) (r : p t a) : a ∈ Y := by
    rcases of_decide_eq_true m with h|⟨xa,i,hi,it⟩
    · exact h
    rcases of_decide_eq_true r with h|⟨_,i,hi,ia⟩
    · exact (none i hi t ht it.1 it.2 (o.near t (sub h))).elim
    · exact (noLink a ha i hi xa.1 ia.1).elim
  have h := sharpMarksF (Y:=Y) (p:=p) o.nd o.size o.free free o.low four (sm xs)
    (fun _ h => sm (sub h)) (by simp [Y,D.ne del]) gain none
    (fun _ h _ _ _ => decide_eq_true (.inl h))
    (fun _ _ _ _ _ xa i hi it => decide_eq_true (.inr ⟨xa,i,hi,it⟩))
    [canonF y z] (by
      intro a ha t ht _ _ d u w
      have ma := plain a t ha ht u w
      have mt := plain t a ht ha w u
      have ne := D.ne d
      simp [Y] at ma mt
      rcases ma with rfl|rfl <;> rcases mt with rfl|rfl <;>
        first | contradiction | rfl | simp [canonF,Nat.min_comm,Nat.max_comm])
  have le : g.d v Y ≤ 2 := List.length_filter_le _ _
  change 9*2 + 8*g.d x (v::W) + D.d x W ≤ 80 + g.d v Y + 2 * D.d x W + 4 + 1 at h
  omega
end Mine
