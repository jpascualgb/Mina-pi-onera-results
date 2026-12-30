import BridgeEightH
import NineNextC
import BalanceEightA
namespace Mine
open Graph

set_option maxHeartbeats 3000000 in
theorem selectBlockH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (branch : (doublesH03 f S (S++T)).length = 9 ∨ doublesH03 f S S ≠ []) :
    let A := doublesH03 f S (S++T)
    let W := zeros85 f S (S++T)
    ∃ i ∈ S, i ∈ A ∧ (∀ t ∈ f.N i T, f.d t W = 1) ∧
      (∃ j ∈ S, g.e i j ∧ j ∉ A ∧ ∃ a ∈ f.N i T, (diff f g).e j a ∧ a ∈ A ∧
        (∀ t ∈ f.N i T, ∀ u ∈ S, f.e t u → u = i ∨ (u = j ∧ t = a)) ∧
        (∀ t ∈ f.N i T, t ∈ A ↔ t = a)) := by
  intro A W
  let K := doublesH03 f S S
  let M := diff f g
  have s : Source g S T 7 := sourceOf (m:=7) o
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨_,_,casesX⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  have si {i : Nat} (h : i ∈ K) : i ∈ S := (List.mem_filter.mp h).1
  have ia {i : Nat} (h : i ∈ K) : i ∈ A :=
    List.mem_filter.mpr ⟨List.mem_append.mpr (.inl (si h)),(List.mem_filter.mp h).2⟩
  have pick : ∃ i ∈ K, ∀ t ∈ f.N i T, f.d t W = 1 := by
    rcases casesX with eight|nine
    · have ne : K ≠ [] := branch.resolve_left (by omega)
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil K ne
      exact ⟨i,hi,fun t ht => ((balanceEight o free low four eight).2.2 i (ia hi) t ht).1⟩
    obtain ⟨_,nd,_,_,ev,_,pos,same,_,zero⟩ := nineInputsHSeven o free low four nine
    obtain ⟨w,ws,off⟩ := s.isolated
    have wz : g.d w S = 0 := by
      by_cases h : 0 < g.d w S
      · obtain ⟨y,hy,e⟩ := g.get h
        exact (off y hy e).elim
      · omega
    have ww : w ∈ S++T := by simp [ws]
    have wW : w ∈ W := List.mem_filter.mpr ⟨ww,by simp [zero w ws wz]⟩
    have only {x a b : Nat} (hx : x ∈ S++T) (ha : a ∈ S++T) (hb : b ∈ S++T)
        (e : M.e x a) (l : M.e x b) : a = b := by
      have u := M.mem.mpr ⟨ha,e⟩
      have v0 := M.mem.mpr ⟨hb,l⟩
      have one : (M.N x (S++T)).length ≤ 1 := (bd x hx).1
      generalize M.N x (S++T) = Y at u v0 one
      cases Y with
      | nil => cases u
      | cons y ys =>
        have z : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using one)
        subst ys
        simp at u v0
        exact u.trans v0.symm
    apply Classical.byContradiction
    intro no
    have exceptional (i : Nat) (hi : i ∈ K) : ∃ t ∈ g.N i T, M.e w t := by
      have bad : ∃ t ∈ f.N i T, f.d t W ≠ 1 := by
        apply Classical.byContradiction
        intro z
        exact no ⟨i,hi,fun t ht => Classical.byContradiction (fun n => z ⟨t,ht,n⟩)⟩
      have one := (goodBlockH08 o free low four i (ia hi)).2.2.2 bad w wW
      obtain ⟨t,ht,wt⟩ := f.get (show 0 < f.d w (f.N i T) by rw [one]; decide)
      obtain ⟨tt,it⟩ := f.mem.mp ht
      have iw : i ∈ S++T := List.mem_append.mpr (.inl (si hi))
      have di : f.d i S = 2 := eq_of_beq (List.mem_filter.mp hi).2
      have mi : M.d i S = 1 := (same i iw).mp di
      obtain ⟨j,js,e⟩ := M.get (by rw [mi]; decide)
      have git : g.e i t := by
        apply Classical.byContradiction
        intro n
        have eq := only iw (List.mem_append.mpr (.inl js)) (List.mem_append.mpr (.inr tt)) e (de.mpr ⟨it,n⟩)
        exact s.sep js (eq.symm ▸ tt)
      have gi : t ∈ g.N i T := g.mem.mpr ⟨tt,git⟩
      refine ⟨t,gi,de.mpr ⟨wt,?_⟩⟩
      intro ge
      have eq := (edgeInputsH03 o free (fun a ha => (bd a ha).2) nb).1.dis i (si hi) w ws t gi (g.mem.mpr ⟨tt,ge⟩)
      subst i
      have := zero w ws wz
      omega
    have bound : K.length ≤ 1 := by
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil K (List.ne_nil_of_length_pos pos)
      obtain ⟨t,ht,e⟩ := exceptional i hi
      have sub : K ⊆ [i] := by
        intro j hj
        obtain ⟨u,hu,l⟩ := exceptional j hj
        have eq := only ww (List.mem_append.mpr (.inr (g.mem.mp ht).1))
          (List.mem_append.mpr (.inr (g.mem.mp hu).1)) e l
        subst u
        exact List.mem_singleton.mpr ((edgeInputsH03 o free (fun a ha => (bd a ha).2) nb).1.dis j (si hj) i (si hi) t hu ht)
      exact nd.length_le_of_subset sub
    unfold K at bound
    omega
  obtain ⟨i,hi,good⟩ := pick
  exact ⟨i,si hi,ia hi,good,parityBlockH08 o free low four (si hi) (eq_of_beq (List.mem_filter.mp hi).2) good⟩
end Mine
