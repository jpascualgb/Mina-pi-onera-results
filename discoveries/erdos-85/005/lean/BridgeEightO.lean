import BridgeEightK
import BridgeEightM

namespace Mine
open Graph

private theorem eqNineN (g : Graph) {x a b : Nat} {U : V}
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
theorem nineTrioH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (nine : (doublesH03 f S (S++T)).length = 9) :
    let A := doublesH03 f S (S++T)
    (∀ s ∈ S, ∀ t ∈ T, (diff f g).e s t → t ∈ A) ∧
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ∈ A ∧ g.e i j ∧ (diff f g).e i k ∧ j ∉ A ∧
      (doublesH03 f S (g.N i T)).length ≤ 1 ∧
      (doublesH03 f S (g.N j T)).length ≤ 1 ∧
      (doublesH03 f S (g.N k T)).length ≤ 3 ∧
      (∀ s ∈ S, s ≠ i → s ≠ j → s ≠ k →
        7 + (doublesH03 f S (g.N s T)).length ≤ g.d s T) := by
  intro A
  have branch : (doublesH03 f S (S++T)).length = 9 ∨ doublesH03 f S S ≠ [] := Or.inl nine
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
  have mode : A.length = 9 ∨ (∃ w ∈ S, w ∉ A ∧ 0 < M.d w S) := Or.inl nine
  have E0 := (edgeInputsH03 o free (fun x hx => (bd x hx).2) nb).1
  obtain ⟨_,_,_,_,_,_,_,same,short,_⟩ := nineInputsHSeven o free low four nine
  have kd : f.d k S = 2 := by
    apply (same k (sw sk)).mpr
    have le : M.d k (S++T) ≤ 1 := (bd k (sw sk)).1
    rw [M.add] at le
    have p := M.pos si (M.sym ik)
    change M.d k S = 1
    omega
  have kx : k ∈ A := List.mem_filter.mpr ⟨sw sk,by simp [kd]⟩
  have small : (doublesH03 f S (g.N i T)).length ≤ 1 := by
    have nd : (doublesH03 f S (g.N i T)).Nodup := (g.nd src.nt i).filter _
    suffices sub : doublesH03 f S (g.N i T) ⊆ [a] from nd.length_le_of_subset sub
    intro t ht
    obtain ⟨bt,d2⟩ := List.mem_filter.mp ht
    obtain ⟨tt,it⟩ := g.mem.mp bt
    have ft := E0.keep i si t (List.mem_append.mpr (.inr tt)) it
    have un : ∃ y ∈ S, f.e t y ∧ y ≠ i := by
      apply Classical.byContradiction
      intro h
      have l := f.one (x:=t) src.ns (fun y hy z hz ey ez => by
        have yi : y = i := Classical.byContradiction (fun n => h ⟨y,hy,ey,n⟩)
        have zi : z = i := Classical.byContradiction (fun n => h ⟨z,hz,ez,n⟩)
        exact yi.trans zi.symm)
      have q : f.d t S = 2 := eq_of_beq d2
      omega
    obtain ⟨y,ys,ty,ne⟩ := un
    exact List.mem_singleton.mpr (((only t (f.mem.mpr ⟨tt,ft⟩) y ys ty).resolve_left ne).2)
  have mid : (doublesH03 f S (g.N j T)).length ≤ 1 := by
    have avoid (t : Nat) (ht : t ∈ (f.N k T).filter (fun t => f.d t W == 1))
        (u : Nat) (us : u ∈ S) (tu : f.e t u) (ju : f.e j u) : False := by
      have jj : g.e j u := by
        apply Classical.byContradiction
        intro n
        have eq := eqNineN M (bd j (sw sj)).1 (sw us) (List.mem_append.mpr (.inr (f.mem.mp ha).1))
          (de.mpr ⟨ju,n⟩) ja
        exact src.sep us (eq.symm ▸ (f.mem.mp ha).1)
      have ui := src.mat j sj u us i si jj (g.sym ij)
      subst u
      obtain ⟨tt,kt⟩ := f.mem.mp (List.mem_filter.mp ht).1
      have tw : t ∈ S++T := List.mem_append.mpr (.inr tt)
      have gt : g.e i t := by
        apply Classical.byContradiction
        intro n
        exact src.sep sk ((eqNineN M (bd i (sw si)).1 (sw sk) tw ik (de.mpr ⟨f.sym tu,n⟩)).symm ▸ tt)
      have gk : g.e k t := by
        apply Classical.byContradiction
        intro n
        exact src.sep si ((eqNineN M (bd k (sw sk)).1 (sw si) tw (M.sym ik) (de.mpr ⟨kt,n⟩)).symm ▸ tt)
      exact M.ne ik (E0.dis i si k sk t (g.mem.mpr ⟨tt,gt⟩) (g.mem.mpr ⟨tt,gk⟩))
    have z := outsideH08I o free low four sk sj kx mode avoid
    have cnt := (goodBlockH08 o free low four k kx).2.1
    have w8 : (zeros85 f S (S++T)).length = 8 := by
      have t := (splitH03 o free low (fun x hx => (bd x hx).1) nb).2.1
      omega
    have gg := short j sj
    rw [g.add] at gg
    have ge := g.pos si (g.sym ij)
    omega
  refine ⟨chargedH08I o free low four mode,i,si,j,sj,k,sk,ia,ij,ik,jn,small,mid,
    thirdBlockH08 o free low four sk kd,?_⟩
  intro s ss ni nj nk
  have avoid (t : Nat) (ht : t ∈ (f.N i T).filter (fun t => f.d t W == 1))
      (u : Nat) (us : u ∈ S) (tu : f.e t u) (su : f.e s u) : False := by
    rcases only t (List.mem_filter.mp ht).1 u us tu with ui|⟨uj,_⟩
    · subst u
      by_cases e : g.e i s
      · exact nj (src.mat i si s ss j sj e ij)
      · exact nk (eqNineN M (bd i (sw si)).1 (sw ss) (sw sk) (de.mpr ⟨f.sym su,e⟩) ik)
    · subst u
      by_cases e : g.e j s
      · exact ni (src.mat j sj s ss i si e (g.sym ij))
      · have at0 := (f.mem.mp ha).1
        have eq := eqNineN M (bd j (sw sj)).1 (sw ss) (List.mem_append.mpr (.inr at0))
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
