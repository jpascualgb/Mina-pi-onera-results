import BridgeEightO
import BridgeEightQ
namespace Mine
open Graph

set_option maxHeartbeats 5000000 in
theorem excludeNineH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (nine : (doublesH03 f S (S++T)).length = 9) : False := by
  let A := doublesH03 f S T
  let X := doublesH03 f S (S++T)
  let W := zeros85 f S (S++T)
  let M := diff f g
  have src : Source g S T 7 := sourceOf (m:=7) o
  have sw {s : Nat} (h : s ∈ S) : s ∈ S++T := List.mem_append.mpr (.inl h)
  have tw {t : Nat} (h : t ∈ T) : t ∈ S++T := List.mem_append.mpr (.inr h)
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨_,_,_,sz,_,_,_,same,short,zero⟩ := nineInputsHSeven o free low four nine
  obtain ⟨charge,i,si,j,sj,k,sk,ix,old,new,jn,ci,cj,ck,out⟩ := nineTrioH08 o free low four nine
  have one := (oneZeroH08 o free low four nine).1
  have m1 (s : Nat) (hs : s ∈ S) : M.d s (S++T) ≤ 1 := (bd s (sw hs)).1
  have orig (s : Nat) (hs : s ∈ S) (d2 : f.d s S = 2) (t : Nat) (tt : t ∈ T)
      (e : f.e s t) : g.e s t := by
    apply Classical.byContradiction
    intro n
    have q := m1 s hs
    rw [M.add] at q
    have a : M.d s S = 1 := (same s (sw hs)).mp d2
    have b := M.pos tt (show M.e s t from de.mpr ⟨e,n⟩)
    omega
  have block (s : Nat) (hs : s ∈ S) (d2 : f.d s S = 2) : 0 < g.d s A := by
    have sx : s ∈ X := List.mem_filter.mpr ⟨sw hs,beq_iff_eq.mpr d2⟩
    suffices ex : ∃ t ∈ f.N s T, t ∈ X by
      obtain ⟨t,ht,tx⟩ := ex
      obtain ⟨tt,st⟩ := f.mem.mp ht
      exact g.pos (show t ∈ A from List.mem_filter.mpr ⟨tt,(List.mem_filter.mp tx).2⟩)
        (orig s hs d2 t tt st)
    by_cases bad : ∃ t ∈ f.N s T, f.d t W ≠ 1
    · obtain ⟨w,ws,off⟩ := src.isolated
      have z : g.d w S = 0 := by
        by_cases p : 0 < g.d w S
        · obtain ⟨y,hy,e⟩ := g.get p
          exact (off y hy e).elim
        · omega
      have ww : w ∈ W := List.mem_filter.mpr ⟨sw ws,beq_iff_eq.mpr (zero w ws z)⟩
      have v0 := (goodBlockH08 o free low four s sx).2.2.2 bad w ww
      obtain ⟨t,ht,wt⟩ := f.get (show 0 < f.d w (f.N s T) by rw [v0]; decide)
      obtain ⟨tt,st⟩ := f.mem.mp ht
      refine ⟨t,ht,charge w ws t tt (de.mpr ⟨wt,?_⟩)⟩
      intro ge
      have eq := (edgeInputsH03 o free (fun a ha => (bd a ha).2) nb).1.dis
        s hs w ws t (g.mem.mpr ⟨tt,orig s hs d2 t tt st⟩) (g.mem.mpr ⟨tt,ge⟩)
      subst w
      have := zero s hs z
      omega
    · have good : ∀ t ∈ f.N s T, f.d t W = 1 := fun t ht =>
        Classical.byContradiction fun n => bad ⟨t,ht,n⟩
      obtain ⟨_,_,_,_,a,ha,_,ax,_⟩ := parityBlockH08 o free low four hs d2 good
      exact ⟨a,ha,ax⟩
  have conv (s : Nat) : (doublesH03 f S (g.N s T)).length = g.d s A := by
    simp only [A,doublesH03,d,N,List.filter_filter,Bool.and_comm]
  rw [conv] at ci cj ck
  have localBound (s : Nat) (hs : s ∈ S) :
      g.d s A + (if f.d s S = 2 then 1 else 0) ≤
      (if s = i then 2 else 0) + (if s = j then 1 else 0) +
      (if s = k then 4 else 0) + (if f.d s S = 0 then 1 else 0) := by
    by_cases a : s = i
    · subst s; simp only [↓reduceIte]; split <;> omega
    by_cases b : s = j
    · subst s
      have n : f.d j S ≠ 2 := fun h => jn (List.mem_filter.mpr ⟨sw sj,beq_iff_eq.mpr h⟩)
      simp only [n,↓reduceIte]
      omega
    by_cases c : s = k
    · subst s; simp only [↓reduceIte]; split <;> omega
    have l := out s hs a b c
    rw [conv] at l
    have q := short s hs
    rw [g.add] at q
    by_cases z : g.d s S = 0
    · have e := zero s hs z
      simp [e,a,b,c]
      omega
    have u : g.d s A = 0 := by omega
    have n : f.d s S ≠ 2 := fun e => (Nat.ne_of_gt (block s hs e)) u
    simp [u,n]
  have sum (U : V) (sub : U ⊆ S) :
      g.E U A + (doublesH03 f S U).length ≤
        2 * U.count i + U.count j + 4 * U.count k + (zeros85 f S U).length := by
    induction U with
    | nil => simp [E,doublesH03,zeros85]
    | cons s U ih =>
      have l := localBound s (sub (by simp))
      have h := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      simp only [E,doublesH03,zeros85,List.map_cons,List.sum_cons,List.count_cons,
        List.filter_cons,beq_iff_eq] at h ⊢
      simp only [apply_ite List.length,List.length_cons] 
      have ai : (if s = i then 2 else 0) = 2 * (if s = i then 1 else 0) := by split <;> decide
      have ak : (if s = k then 4 else 0) = 4 * (if s = k then 1 else 0) := by split <;> decide
      rw [ai,ak] at l
      by_cases d2 : f.d s S = 2 <;> by_cases d0 : f.d s S = 0 <;>
        simp [d2,d0] at l ⊢ <;> omega
  have b := sum S (fun _ h => h)
  rw [g.flip,src.ns.count_of_mem si,src.ns.count_of_mem sj,src.ns.count_of_mem sk] at b
  have l : A.length ≤ g.E A S := by
    have lo (t : Nat) (ht : t ∈ A) : 1 ≤ g.d t S := by
      obtain ⟨tt,d2⟩ := List.mem_filter.mp ht
      have h : f.d t S = 2 := eq_of_beq d2
      have r : (diff f g).d t (S++T) ≤ 1 := (bd t (tw tt)).1
      rw [(diff f g).add] at r
      have := bal g f t S
      omega
    simpa using g.lower lo
  change A.length + (doublesH03 f S S).length = 9 at sz
  omega
end Mine
