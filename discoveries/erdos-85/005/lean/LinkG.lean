import CommonHFive

namespace Mine

theorem unionFilterH05T3 (L : V) (p q : Nat → Bool) :
    (L.filter (fun a => p a || q a)).length ≤
      (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
      cases hp : p a <;> cases hq : q a <;>
        simp [hp, hq] at * <;> omega

theorem commonCountH05T3 {g : Graph} {U : V} {x y : Nat}
    (nd : U.Nodup) (free : Free g U)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    g.d y (g.N x U) ≤ 1 := by
  apply g.one (g.nd nd x)
  intro a ha b hb hya hyb
  obtain ⟨haU, hxa⟩ := g.mem.mp ha
  obtain ⟨hbU, hxb⟩ := g.mem.mp hb
  exact free x hx y hy hxy a haU b hbU hxa hya hxb hyb

theorem twoInSH05T3 {g : Graph} {S T : V} {v y z : Nat}
    (o : Original g v S T 9)
    (hy : y ∈ S ++ T) (hz : z ∈ S ++ T)
    (hs : g.d v [y, z] = 2) :
    y ∈ S ∧ z ∈ S := by
  have hn : g.e v y ∧ g.e v z := by
    cases h₁ : g.e v y <;> cases h₂ : g.e v z <;>
      simp [Graph.d, Graph.N, h₁, h₂] at hs ⊢
  constructor
  · rcases List.mem_append.mp hy with hyS | hyT
    · exact hyS
    · exact (o.far y hyT hn.1).elim
  · rcases List.mem_append.mp hz with hzS | hzT
    · exact hzS
    · exact (o.far z hzT hn.2).elim


def originalLinksH05 (g f : Graph) (W : V) (x y z : Nat) :=
  (ZH05 g f W x).filter (fun a => g.e y a || g.e z a)

theorem linkLimitH05 {g f : Graph} {S T : V} {v x y z : Nat}
    (o : Original g v S T 9)
    (hx : x ∈ S++T) (hy : y ∈ S++T) (hz : z ∈ S++T)
    (xy : (diff f g).e x y) (xz : (diff f g).e x z) :
    (originalLinksH05 g f (S++T) x y z).length +
      (if g.e x v then 1 else 0) * g.d v [y,z] ≤ 2 := by
  let W := S++T
  let Z := ZH05 g f W x
  have count (i) (hi : i ∈ W) (m : (diff f g).e x i) :
      g.d i Z + (if g.e x v && g.e v i then 1 else 0) ≤ 1 := by
    have common := commonCountH05T3 o.nd o.free
      (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hi) ((diff f g).ne m)
    have nd := (List.nodup_cons.mp o.nd).2
    have le : g.d i Z ≤ g.d i (g.N x W) := by
      apply (g.nd ((g.nd nd x).filter (f.e x)) i).length_le_of_subset
      intro a ha
      obtain ⟨az,ia⟩ := g.mem.mp ha
      exact g.mem.mpr ⟨(List.mem_filter.mp az).1,ia⟩
    by_cases h : (g.e x v && g.e v i) = true
    · obtain ⟨xv,vi⟩ := Bool.and_eq_true_iff.mp h
      have zero : g.d i Z = 0 := by
        apply Classical.byContradiction
        intro hn
        obtain ⟨a,ha,ia⟩ := g.get (show 0 < g.d i Z by omega)
        have hax := g.mem.mp (List.mem_filter.mp ha).1
        exact sharedNeighborExcludesLinkH04T2 g (v::W) x i v a o.free
          (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hi) (by simp)
          (List.mem_cons_of_mem _ hax.1) ((diff f g).ne m)
          (fun e => (List.nodup_cons.mp o.nd).1 (e ▸ hax.1)) xv (g.sym vi) hax.2 ia
      simp [zero,h]
    · rw [ite_eq_right h,Nat.add_zero]
      exact Nat.le_trans le (Nat.le_trans
        ((g.nd (g.nd nd x) i).length_le_of_subset (by
          intro a ha
          obtain ⟨ax,ia⟩ := g.mem.mp ha
          exact g.mem.mpr ⟨g.mem.mpr ⟨List.mem_cons_of_mem _ (g.mem.mp ax).1,(g.mem.mp ax).2⟩,ia⟩)) common)
  have cy := count y hy xy
  have cz := count z hz xz
  have u := unionFilterH05T3 Z (g.e y) (g.e z)
  change (Z.filter (fun a => g.e y a || g.e z a)).length + _ ≤ 2
  change (Z.filter (g.e y)).length + _ ≤ 1 at cy
  change (Z.filter (g.e z)).length + _ ≤ 1 at cz
  cases ex : g.e x v <;> cases ey : g.e v y <;> cases ez : g.e v z <;>
    simp only [ex,ey,ez,Graph.d,Graph.N,List.filter_cons,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,List.filter_nil,List.length_nil,List.length_cons] at cy cz ⊢ <;> omega
end Mine
