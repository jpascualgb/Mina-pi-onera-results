import BridgeEightI
namespace Mine
open Graph

set_option maxHeartbeats 3000000 in
theorem oneZeroH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (nine : (doublesH03 f S (S++T)).length = 9) :
    (zeros85 f S S).length = 1 ∧ (zeros85 f S T).length = 7 := by
  let W := zeros85 f S (S++T)
  let Z := zeros85 f S T
  have src : Source g S T 7 := sourceOf (m:=7) o
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨_,tot,_⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  have split : (zeros85 f S S).length + Z.length = 8 := by
    have e : (zeros85 f S (S++T)).length = 8 := by omega
    simpa only [Z,zeros85,List.filter_append,List.length_append] using e
  obtain ⟨_,_,_,_,_,_,_,_,_,zero⟩ := nineInputsHSeven o free low four nine
  obtain ⟨w,ws,off⟩ := src.isolated
  have wz : g.d w S = 0 := by
    by_cases h : 0 < g.d w S
    · obtain ⟨y,hy,e⟩ := g.get h
      exact (off y hy e).elim
    · omega
  have wzs : w ∈ zeros85 f S S := List.mem_filter.mpr ⟨ws,beq_iff_eq.mpr (zero w ws wz)⟩
  have pos := List.length_pos_of_mem wzs
  obtain ⟨i,si,ia,good,j,sj,ij,_,a,_,_,_,only,_⟩ :=
    selectBlockH08 o free low four (.inl nine)
  have seven := (goodBlockH08 o free low four i ia).1
  have iw : i ∈ S++T := List.mem_append.mpr (.inl si)
  have di : f.d i S = 2 := eq_of_beq (List.mem_filter.mp ia).2
  have fij : f.e i j := by
    apply Classical.byContradiction
    intro n
    have p := (diff g f).pos (show j ∈ S++T from List.mem_append.mpr (.inl sj)) (de.mpr ⟨ij,n⟩)
    exact (Nat.ne_of_gt p) (nb i si)
  have dj := f.pos si (f.sym fij)
  have reach (t : Nat) (ht : t ∈ f.N i T) : 1 ≤ f.d t Z := by
    have et : f.d t W = 1 := good t ht
    obtain ⟨u,hu,tu⟩ := f.get (show 0 < f.d t W by omega)
    obtain ⟨uw,zu⟩ := List.mem_filter.mp hu
    have du : f.d u S = 0 := eq_of_beq zu
    rcases List.mem_append.mp uw with us|ut
    · rcases only t ht u us tu with h|⟨h,_⟩ <;> subst u <;> omega
    · exact f.pos (show u ∈ Z from List.mem_filter.mpr ⟨ut,zu⟩) tu
  have cap (u : Nat) (hu : u ∈ Z) : f.d u (f.N i T) ≤ 1 := by
    obtain ⟨ut,zu⟩ := List.mem_filter.mp hu
    have uw : u ∈ S++T := List.mem_append.mpr (.inr ut)
    have ne : i ≠ u := fun h => src.sep si (h.symm ▸ ut)
    apply Nat.le_trans _ (commonCountH05T3 src.nd free iw uw ne)
    apply (f.nd (f.nd src.nt i) u).length_le_of_subset
    intro t ht
    obtain ⟨it,e⟩ := f.mem.mp ht
    obtain ⟨tt,l⟩ := f.mem.mp it
    exact f.mem.mpr ⟨f.mem.mpr ⟨List.mem_append.mpr (.inr tt),l⟩,e⟩
  have lowerBound := f.lower reach
  rw [f.flip,Nat.one_mul] at lowerBound
  have enough := Nat.le_trans lowerBound (f.upper cap)
  change (zeros85 f S S).length = 1 ∧ Z.length = 7
  omega
end Mine
