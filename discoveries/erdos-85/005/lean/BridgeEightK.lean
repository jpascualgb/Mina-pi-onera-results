import BridgeEightI
import BridgeEightJ

namespace Mine
open Graph

private theorem eqK (g : Graph) {x a b : Nat} {U : V}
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

set_option maxHeartbeats 3000000 in
theorem outsideFromGraphH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (branch : (doublesH03 f S (S++T)).length = 9 ∨ doublesH03 f S S ≠ []) :
    let A := doublesH03 f S (S++T)
    (∀ s ∈ S, ∀ t ∈ T, (diff f g).e s t → t ∈ A) ∧
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ∈ A ∧ g.e i j ∧ (diff f g).e i k ∧ j ∉ A ∧
      (∀ s ∈ S, s ≠ i → s ≠ j → s ≠ k →
        7 + (doublesH03 f S (g.N s T)).length ≤ g.d s T) := by
  intro A
  let W := zeros85 f S (S++T)
  let M := diff f g
  have src : Source g S T 7 := sourceOf (m:=7) o
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨_,_,casesX⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  obtain ⟨i,si,ia,good,j,sj,ij,jn,a,ha,ja,_,only,_⟩ :=
    selectBlockH08 o free low four branch
  have sw {s : Nat} (h : s ∈ S) : s ∈ S++T := List.mem_append.mpr (.inl h)
  have two : f.d i S = 2 := eq_of_beq (List.mem_filter.mp ia).2
  have mi : 0 < M.d i S := by
    have le := g.one src.ns (src.mat i si)
    have h := bal g f i S
    unfold M
    omega
  obtain ⟨k,sk,ik⟩ := M.get mi
  have mode : A.length = 9 ∨ (∃ w ∈ S, w ∉ A ∧ 0 < M.d w S) := by
    rcases casesX with eight|nine
    · obtain ⟨w,ws,off⟩ := src.isolated
      have pos : 0 < f.d w S := by
        by_cases h : 0 < f.d w S
        · exact h
        have ww : w ∈ W := List.mem_filter.mpr ⟨sw ws,by simp [show f.d w S = 0 by omega]⟩
        obtain ⟨t,tt,wt,it⟩ := (balanceEight o free low four eight).2.1 w ww i ia
        rcases only t (f.mem.mpr ⟨tt,it⟩) w ws (f.sym wt) with wi|⟨wj,_⟩
        · subst w; omega
        · subst w; exact (off i si (g.sym ij)).elim
      obtain ⟨u,us,wu⟩ := f.get pos
      have m (y : Nat) (ys : y ∈ S) (e : f.e w y) : M.e w y := de.mpr ⟨e,off y ys⟩
      refine Or.inr ⟨w,ws,?_,M.pos us (m u us wu)⟩
      intro wa
      have le := f.one (x:=w) src.ns (fun y hy z hz wy wz =>
        eqK M (bd w (sw ws)).1 (sw hy) (sw hz) (m y hy wy) (m z hz wz))
      have d2 : f.d w S = 2 := eq_of_beq (List.mem_filter.mp wa).2
      omega
    · exact Or.inl nine
  refine ⟨chargedH08I o free low four mode,i,si,j,sj,k,sk,ia,ij,ik,jn,?_⟩
  intro s ss ni nj nk
  have avoid (t : Nat) (ht : t ∈ (f.N i T).filter (fun t => f.d t W == 1))
      (u : Nat) (us : u ∈ S) (tu : f.e t u) (su : f.e s u) : False := by
    rcases only t (List.mem_filter.mp ht).1 u us tu with ui|⟨uj,_⟩
    · subst u
      by_cases e : g.e i s
      · exact nj (src.mat i si s ss j sj e ij)
      · exact nk (eqK M (bd i (sw si)).1 (sw ss) (sw sk) (de.mpr ⟨f.sym su,e⟩) ik)
    · subst u
      by_cases e : g.e j s
      · exact ni (src.mat j sj s ss i si e (g.sym ij))
      · have at0 := (f.mem.mp ha).1
        have eq := eqK M (bd j (sw sj)).1 (sw ss) (List.mem_append.mpr (.inr at0))
          (de.mpr ⟨f.sym su,e⟩) ja
        exact src.sep ss (eq.symm ▸ at0)
  have h := outsideH08I o free low four si ss ia mode avoid
  have allgood : ((f.N i T).filter (fun t => f.d t W == 1)) = f.N i T :=
    List.filter_eq_self.mpr fun t ht => beq_iff_eq.mpr (good t ht)
  have seven := (goodBlockH08 o free low four i ia).1
  change ((f.N i T).filter (fun t => f.d t W == 1)).length +
    (doublesH03 f S (g.N s T)).length ≤ g.d s T at h
  rw [allgood,seven] at h
  exact h
end Mine
