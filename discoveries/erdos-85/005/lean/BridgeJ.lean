import RepsG
namespace Mine
open Graph TagH03
theorem joinRowsF {g : Graph} {x : Nat} {U Y : V} {c : Nat → Nat → TagH03}
    {J : List (Nat × Nat)} (nd : (x::U).Nodup) (fg : Free g (x::U))
    (nj : J.Nodup) (inc : ∀ p ∈ J, ¬awayF x p)
    (first : (billH03 g (x::U) Y c).Nodup)
    (sep : ∀ a ∈ billH03 g (x::U) Y c,
      (∀ t, a = dst t → dst t ∉ billH03 g U (g.N x (x::U)) (fun _ => dst)) ∧
      (∀ p, a = cut p → awayF x p)) :
    (billH03 g (x::U) Y c ++ billH03 g U (g.N x (x::U)) (fun _ => dst) ++ J.map cut).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨first,ndSecondF nd fg,?_⟩,
    ndMapF nj cut (fun _ _ _ _ h => TagH03.cut.inj h),?_⟩
  · intro a ha b hb eq
    obtain ⟨u,_,hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    exact (sep a ha).1 t eq hb
  · intro a ha b hb eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with h|h
    · exact inc p hp ((sep a h).2 p eq)
    · obtain ⟨u,_,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
      contradiction

theorem exactCoverageF {g f : Graph} {W Y : V}
    {v x y t : Nat} {p : Nat → Nat → Bool}
    (fg : Free g (v :: W)) (ff : Free f W)
    (hx : x ∈ W) (sub : Y ⊆ W)
    (dir : ∀ a ∈ Y, ∀ b ∈ W, (diff g f).e a b → p a b)
    (link : ∀ a ∈ W, ∀ b ∈ W, (diff g f).e a b → retainedH04T2 g f x a →
      ∀ z ∈ Y, retainedH04T2 g f z b → p a b)
    (hy : y ∈ Y) (hxy : (diff f g).e x y)
    (ht : t ∈ g.N y (v :: W)) :
    ∃ c, ChargeH04FR g f W p v x y t c := by
  obtain ⟨hu, gy⟩ := g.mem.mp ht
  rcases List.mem_cons.mp hu with e | hw
  · exact ⟨.viaV y, .viaV e gy⟩
  by_cases fy : f.e y t
  · by_cases path : ∃ a ∈ v :: W, g.e x a ∧ g.e a t
    · obtain ⟨a, ha, ga, gat⟩ := path
      have hyu : y ∈ v :: W := List.mem_cons.mpr (.inr (sub hy))
      have loss (hl : a = v ∨ ¬ f.e x a) :
          ChargeH04FR g f W p v x y t (.lost y a) :=
        .lost a hw gy fy ha ga gat hl
          (lostCapacityH04FR fg hyu ha hxy ga ht gat)
      rcases List.mem_cons.mp ha with av | aw
      · exact ⟨_, loss (.inl av)⟩
      by_cases fa : f.e x a
      · have d := markedDeletionH04T1 ff hx (sub hy) hw aw
          hxy gy fy ga fa gat
        have m := link a aw t hw d ⟨ga,fa⟩ y hy ⟨gy,fy⟩
        exact ⟨orientedH04 p a t, .viaZ a hw gy fy aw ga fa d m⟩
      · exact ⟨_, loss (.inr fa)⟩
    · have ne : t ≠ x := by
        intro e
        subst t
        exact (de.mp hxy).2 (g.sym gy)
      exact ⟨.dst t, .dst hw gy fy ne path
        (destinationExclusionH04FR path)⟩
  · have d : (diff g f).e y t := de.mpr ⟨gy, fy⟩
    have m := dir y hy t hw d
    exact ⟨orientedH04 p y t, .direct hw d m⟩


theorem realMarksF {g f : Graph} {W Y : V} {v x : Nat} {p : Nat → Nat → Bool}
    (nd : (v::W).Nodup) (n : (v::W).length = 81)
    (fg : Free g (v::W)) (ff : Free f W)
    (low : ∀ u ∈ v::W, 9 ≤ g.d u (v::W)) (four : edges (diff g f) W = 4)
    (hx : x ∈ W) (sub : Y ⊆ W) (ny : Y.Nodup)
    (gain : ∀ y ∈ Y, (diff f g).e x y)
    (dir : ∀ a ∈ Y, ∀ b ∈ W, (diff g f).e a b → p a b)
    (link : ∀ a ∈ W, ∀ b ∈ W, (diff g f).e a b → retainedH04T2 g f x a →
      ∀ z ∈ Y, retainedH04T2 g f z b → p a b)
    (Q : List (Nat × Nat))
    (both : ∀ a ∈ W, ∀ t ∈ W, a ≠ x → t ≠ x → (diff g f).e a t →
      p a t → p t a → canonF a t ∈ Q) :
    9 * Y.length + 8 * g.d x (v::W) + (diff g f).d x W ≤
      80 + g.d v Y + Y.length * ((diff g f).d x W + (if g.e x v then 1 else 0)) +
      4 + Q.length := by
  let d := diff g f
  let U := (v::W).erase x
  let B := repsF d W
  let J := (d.N x W).map (canonF x)
  let L := d.N x W ++ (if g.e x v then [v] else [])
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
    | lost a _ _ _ ha ga _ loss _ =>
      have al : a ∈ L := by
        by_cases av : a = v
        · subst a
          simp [L,ga]
        exact List.mem_append.mpr (.inl (d.mem.mpr ⟨(List.mem_cons.mp ha).resolve_left av,
          de.mpr ⟨ga,loss.resolve_left av⟩⟩))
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
  have ll : L.length = J.length + (if g.e x v then 1 else 0) := by
    cases t : g.e x v <;> simp [L,J,t]
  have z := marksH03 g x v _ U Y L B J Q c ndx ny
    (by unfold U; rw [List.length_erase_of_mem ox,n]) ((repsLenF d W).trans four) ll
    ys (fun y hy => by rw [deg]; exact low y ((mem _).mp hy)) allnd allsub
  rw [deg x] at z
  simpa only [J,List.length_map,Graph.d,d] using z

end Mine
namespace Mine
open Graph
theorem singleFullF {g f : Graph} {S T : V} {v x e : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (four : edges (diff g f) (S ++ T) = 4)
    (loc : (x ∈ S ∧ e = 1) ∨ (x ∈ T ∧ e = 0))
    (pos : 0 < (diff f g).d x (S++T)) :
    let d := g.d x (v::(S++T))
    let m := (diff f g).d x (S++T)
    let b := (diff g f).d x (S++T)
    (9 + 8*d + b ≤ 80 + 1 + (b + e) + 4) ∧
    ∃ s q : Nat, s ≤ m ∧ q + b ≤ 4 ∧
        9*m + 8*d + b ≤ 80 + s + m * (b + e) + 4 + q := by
  classical
  intro d m b
  let W := S++T
  let D := diff g f
  let M := diff f g
  have hx : x ∈ W := List.mem_append.mpr (loc.imp And.left And.left)
  have ind : (if g.e x v then 1 else 0 : Nat) = e := by
    rcases loc with ⟨hs,rfl⟩|⟨ht,rfl⟩
    · simp [g.sym (o.near x hs)]
    · simp [show ¬g.e x v from fun h => o.far x ht (g.sym h)]
  constructor
  · obtain ⟨y,hy,gain⟩ := M.get pos
    let p := fun a t => decide (singleMarkH04T2 g f x y a t)
    have h := realMarksF (Y:=[y]) (p:=p) o.nd o.size o.free free o.low four hx
      (by intro a ha; simp at ha; exact ha.symm ▸ hy) (by simp)
      (by intro a ha; simp at ha; exact ha.symm ▸ gain)
      (by intro a ha t _ _; exact decide_eq_true (.inl (List.mem_singleton.mp ha)))
      (by
        intro a _ t _ _ h z hz hz'
        obtain rfl := List.mem_singleton.mp hz
        exact decide_eq_true (.inr ⟨h,hz'⟩)) []
      (by
        intro a ha t ht _ _ del u w
        exact False.elim (singleNoDoubleH04T2 g f W x y a t
          (fun i hi j hj ne k hk l hl => o.free i (List.mem_cons_of_mem _ hi)
            j (List.mem_cons_of_mem _ hj) ne k (List.mem_cons_of_mem _ hk)
            l (List.mem_cons_of_mem _ hl)) hx hy ha ht (M.ne gain) (de.mp del).1
            (of_decide_eq_true u) (of_decide_eq_true w)))
    rw [ind] at h
    have le : g.d v [y] ≤ 1 := List.length_filter_le _ _
    simp only [List.length_cons,List.length_nil] at h
    dsimp [d,b]
    omega
  · let Y := M.N x W
    let Q := (repsF D W).filter (awayF x)
    have nw := (List.nodup_cons.mp o.nd).2
    have h := realMarksF (Y:=Y) (p:=fun _ _ => true) o.nd o.size o.free free o.low four hx
      (fun _ a => (M.mem.mp a).1) (M.nd nw x) (fun _ a => (M.mem.mp a).2)
      (by intros; rfl) (by intros; rfl) Q
      (by
        intro a ha t ht ax tx del _ _
        refine List.mem_filter.mpr ⟨repsMemF ha ht del,decide_eq_true ?_⟩
        change min a t ≠ x ∧ max a t ≠ x
        omega)
    rw [ind] at h
    exact ⟨g.d v Y,Q.length,List.length_filter_le _ _,
      Nat.le_trans (awaySizeF (d:=D) nw hx) (Nat.le_of_eq four),h⟩

theorem positiveBaseF {g f : Graph} {S T : V} {v x e : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S ++ T) = 4)
    (loc : (x ∈ S ∧ e = 1) ∨ (x ∈ T ∧ e = 0))
    (pos : 0 < (diff f g).d x (S++T)) :
    let d := g.d x (v::(S++T))
    let m := (diff f g).d x (S++T)
    let b := (diff g f).d x (S++T)
    d = 9 ∧ m = b + e ∧ m ≤ 2 := by
  intro d m b
  have hx : x ∈ S++T := List.mem_append.mpr (loc.imp And.left And.left)
  obtain ⟨single,full⟩ := singleFullF o free four loc pos
  have ind : (if g.e x v then 1 else 0 : Nat) = e := by
    rcases loc with ⟨hs,rfl⟩|⟨ht,rfl⟩
    · simp [g.sym (o.near x hs)]
    · simp [show ¬g.e x v from fun h => o.far x ht (g.sym h)]
  have he : e ≤ 1 := by rw [← ind]; split <;> decide
  obtain ⟨_,_,bal⟩ := startH03 o free low x hx
  rw [ind] at bal
  change d + m = 9 + b + e at bal
  have deg : 9 ≤ d := o.low x (List.mem_cons_of_mem _ hx)
  have cost : b ≤ 4 := by rw [← four]; exact incidentBudget (diff g f) hx
  have dd : d = 9 := by omega
  have eq : b + e = m := by omega
  refine ⟨dd,eq.symm,?_⟩
  obtain ⟨s,q,hs,hq,hf⟩ := full
  change 9*m + 8*d + b ≤ 80 + s + m * (b + e) + 4 + q at hf
  rw [eq] at hf
  have choices : m ≤ 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases choices with a|a|a|a
  · exact a
  all_goals rw [a] at hf; omega
end Mine
