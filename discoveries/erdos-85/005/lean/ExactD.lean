import CommonHFive

namespace Mine


/- Lema auxiliar: un predicado cuyo soporte está contenido en una lista
   sin duplicados admite una enumeración exacta sin duplicados. -/
theorem finiteExactH05T1 {α : Type} (L : List α) (nd : L.Nodup)
    (P : α → Bool) (cover : ∀ a, P a = true → a ∈ L) :
    ∃ Q : List α, Q.Nodup ∧ ∀ a, a ∈ Q ↔ P a = true := by
  refine ⟨L.filter P, nd.filter _, ?_⟩
  intro a
  simp only [List.mem_filter]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨cover a h, h⟩


theorem exactExistsH05 {g f : Graph} {W : V} (nd : W.Nodup) (x y z : Nat) :
    ∃ Q, exactQH05 g f W x y z Q := by
  classical
  let P := fun b => decide (doubleH05 g f W x y z b)
  obtain ⟨Q,hq,eq⟩ := finiteExactH05T1 (arcs (diff g f) W W) (arcNd _ nd nd) P (by
    rintro ⟨a,t⟩ h
    obtain ⟨ha,ht,_,_,_,d,_⟩ := of_decide_eq_true h
    exact arcMem.mpr ⟨ha,ht,d⟩)
  exact ⟨Q,hq,fun b => by simpa [P] using eq b⟩

theorem pairBoundH05 {g f : Graph} {S T : V} {v x y z : Nat} {Q : List (Nat × Nat)}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (four : edges (diff g f) (S ++ T) = 4)
    (hx : x ∈ S++T) (hy : y ∈ S++T) (hz : z ∈ S++T) (ne : y ≠ z)
    (xy : (diff f g).e x y) (xz : (diff f g).e x z)
    (q : exactQH05 g f (S++T) x y z Q) :
    18 + 8*g.d x (v::(S++T)) + (diff g f).d x (S++T) ≤
      80 + g.d v [y,z] + 2*((diff g f).d x (S++T) + (if g.e x v then 1 else 0)) +
      4 + Q.length := by
  classical
  let p := fun a t => decide (pairMarkH04T2 g f x y z a t)
  refine realMarksF (Y:=[y,z]) (p:=p) o.nd o.size o.free free o.low four hx
    ?_ (by simp [ne]) ?_ ?_ ?_ Q ?_
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> assumption
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> assumption
  · intro a ha t _ _
    exact decide_eq_true (.inl (by simpa using ha))
  · intro a _ t _ _ r i hi u
    apply decide_eq_true
    refine .inr ⟨r,?_⟩
    simp at hi
    rcases hi with rfl|rfl <;> simp [u]
  · intro a ha t ht ax tx d u w
    apply (q.2 _).mpr
    rcases Nat.lt_or_gt_of_ne ((diff g f).ne d) with h|h
    · rw [canonF,Nat.min_eq_left (Nat.le_of_lt h),Nat.max_eq_right (Nat.le_of_lt h)]
      exact ⟨ha,ht,h,ax,tx,d,of_decide_eq_true u,of_decide_eq_true w⟩
    · rw [canonF,Nat.min_eq_right (Nat.le_of_lt h),Nat.max_eq_left (Nat.le_of_lt h)]
      exact ⟨ht,ha,h,tx,ax,(diff g f).sym d,of_decide_eq_true w,of_decide_eq_true u⟩
end Mine
