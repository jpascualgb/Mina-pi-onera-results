import BridgeEightI
import BridgeEightJ
import BalanceEightA

namespace Mine
open Graph

private theorem atMostSlots (g : Graph) {x a b : Nat} {U : V}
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

set_option maxHeartbeats 3200000 in
theorem sevenSlotsH08 {g f : Graph} {S T : V} {v k y z s u : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (eight : (doublesH03 f S (S++T)).length = 8)
    (charge : ∀ i ∈ S, ∀ t ∈ T, (diff f g).e i t → t ∈ doublesH03 f S (S++T))
    (back : ∀ a ∈ T, ∀ b ∈ T, f.e a b → g.e a b)
    (ks : k ∈ S) (ka : k ∈ doublesH03 f S (S++T))
    (yt : y ∈ T) (ya : y ∈ doublesH03 f S (S++T))
    (zt : z ∈ T) (za : z ∈ doublesH03 f S (S++T))
    (yz : g.e y z) (del : ¬ f.e y z) (nkz : ¬ g.e k z)
    (ss : s ∈ S) (us : u ∈ S) (uk : u ≠ k)
    (ys : f.e y s) (su : g.e s u) (nuz : ¬ g.e u z) : False := by
  let X := doublesH03 f S (S++T)
  have src : Source g S T 7 := sourceOf (m:=7) o
  have sw {i : Nat} (h : i ∈ S) : i ∈ S++T := List.mem_append.mpr (.inl h)
  have tw {i : Nat} (h : i ∈ T) : i ∈ S++T := List.mem_append.mpr (.inr h)
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  have ed := (edgeInputsH03 o free (fun x hx => (bd x hx).2) nb).1
  obtain ⟨_,cover,unit⟩ := balanceEight o free low four eight
  let R := (S.erase k).erase u
  have size : R.length = 7 := by
    have hu := src.ns.mem_erase_iff.mpr ⟨uk,us⟩
    unfold R
    rw [List.length_erase_of_mem hu,List.length_erase_of_mem ks,o.degree] <;> decide
  have owners (t : Nat) (ht : t ∈ g.N y T) : ∃ i ∈ R, g.e i t = true := by
    obtain ⟨tt,gt⟩ := g.mem.mp ht
    have pos : 0 < g.d t S := by
      apply Classical.byContradiction
      intro h
      have zero : f.d t S = 0 := by
        by_cases p : 0 < f.d t S
        · obtain ⟨i,hi,e⟩ := f.get p
          have m : (diff f g).e i t := de.mpr ⟨f.sym e,fun l => h (g.pos hi (g.sym l))⟩
          have two : f.d t S = 2 := eq_of_beq (List.mem_filter.mp (charge i hi t tt m)).2
          have one : (diff f g).d t (S++T) ≤ 1 := (bd t (tw tt)).1
          have eq := bal g f t S
          have add := (diff f g).add t S T
          omega
        · omega
      have zw : t ∈ zeros85 f S (S++T) := List.mem_filter.mpr ⟨tw tt,beq_iff_eq.mpr zero⟩
      obtain ⟨c,ct,tc,zc⟩ := cover t zw z za
      have ne : t ≠ z := by
        intro htz
        have two : f.d z S = 2 := eq_of_beq (List.mem_filter.mp za).2
        subst t
        omega
      have e := src.free t (tw tt) z (tw zt) ne y (tw yt) c (tw ct)
        (g.sym gt) (g.sym yz) (back t tt c ct tc) (back z zt c ct zc)
      subst c
      exact del (f.sym zc)
    obtain ⟨i,hi,ti⟩ := g.get pos
    have it := g.sym ti
    have keep (ne : t ≠ z) : f.e y t := by
      apply Classical.byContradiction
      intro n
      exact ne (ed.low y yt t tt z zt gt yz n del)
    have ik : i ≠ k := by
      intro e
      subst i
      have fy := keep (fun l => nkz (l ▸ it))
      have fk := ed.keep k ks t (tw tt) it
      have le : f.d t X ≤ 1 := Nat.le_of_eq (unit k ka t (f.mem.mpr ⟨tt,fk⟩)).2
      have eq := atMostSlots f le ka ya (f.sym fk) (f.sym fy)
      exact src.sep ks (eq.symm ▸ yt)
    have iu : i ≠ u := by
      intro e
      subst i
      have fy := keep (fun l => nuz (l ▸ it))
      have fu := ed.keep u us t (tw tt) it
      have ne : y ≠ u := fun h => src.sep us (h ▸ yt)
      have eq := free y (tw yt) u (sw us) ne s (sw ss) t (tw tt)
        ys (f.sym (ed.keep s ss u (sw us) su)) fy fu
      exact src.sep ss (eq.symm ▸ tt)
    exact ⟨i,(src.ns.erase k).mem_erase_iff.mpr ⟨iu,src.ns.mem_erase_iff.mpr ⟨ik,hi⟩⟩,it⟩
  have lim : g.d y T ≤ R.length := by
    apply countMatch (fun t i => g.e i t = true) (g.N y T) R (g.nd src.nt y) owners
    intro a ha b hb i hi ia ib
    have is0 := List.mem_of_mem_erase (List.mem_of_mem_erase hi)
    obtain ⟨ha',ya'⟩ := g.mem.mp ha
    obtain ⟨hb',yb'⟩ := g.mem.mp hb
    exact src.free y (tw yt) i (sw is0) (fun h => src.sep is0 (h ▸ yt))
      a (tw ha') b (tw hb') ya' ia yb' ib
  have big := src.low y yt
  rw [g.add] at big
  have small := src.ext y yt
  omega
end Mine
