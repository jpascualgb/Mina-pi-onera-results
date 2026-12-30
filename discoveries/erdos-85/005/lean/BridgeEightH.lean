import BridgeEightG
namespace Mine
open Graph

private theorem equalH08 {f : Graph} {x a b : Nat} {U : V}
    (h : f.d x U ≤ 1) (ha : a ∈ U) (hb : b ∈ U) (p : f.e x a) (q : f.e x b) : a = b := by
  have i := f.mem.mpr ⟨ha,p⟩
  have j := f.mem.mpr ⟨hb,q⟩
  unfold d at h
  generalize f.N x U = l at h i j
  cases l with
  | nil => cases i
  | cons y l =>
    cases l with
    | nil => simp at i j; exact i.trans j.symm
    | cons => simp only [List.length_cons] at h; omega

set_option maxHeartbeats 3000000 in
theorem parityBlockH08 {g f : Graph} {S T : V} {v i : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (si : i ∈ S) (di : f.d i S = 2)
    (good : ∀ t ∈ f.N i T, f.d t (zeros85 f S (S++T)) = 1) :
    let A := doublesH03 f S (S++T)
    let B := f.N i T
    ∃ j ∈ S, g.e i j ∧ j ∉ A ∧ ∃ a ∈ B, (diff f g).e j a ∧ a ∈ A ∧
      (∀ t ∈ B, ∀ u ∈ S, f.e t u → u = i ∨ (u = j ∧ t = a)) ∧
      (∀ t ∈ B, t ∈ A ↔ t = a) := by
  intro A B
  have s : Source g S T 7 := sourceOf (m:=7) o
  let M := diff f g
  have iw : i ∈ S++T := by simp [si]
  have ia : i ∈ A := List.mem_filter.mpr ⟨iw,by simp [di]⟩
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨cap,_,_⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  obtain ⟨seven,_,reach,_⟩ := goodBlockH08 o free low four i ia
  have m1 (x : Nat) (hx : x ∈ S++T) : M.d x (S++T) ≤ 1 := (bd x hx).1
  have needM (x : Nat) (hx : x ∈ A) : ∃ y ∈ S, M.e x y := by
    obtain ⟨xw,d2⟩ := List.mem_filter.mp hx
    have d0 : f.d x S = 2 := eq_of_beq d2
    have small : g.d x S ≤ 1 := by
      rcases List.mem_append.mp xw with h|h
      · exact g.one s.ns (s.mat x h)
      · exact s.ext x h
    have e := bal g f x S
    exact M.get (show 0 < (diff f g).d x S by omega)
  obtain ⟨k,ks,mk⟩ := needM i ia
  have tw {t : Nat} (ht : t ∈ B) : t ∈ S++T := List.mem_append.mpr (.inr (f.mem.mp ht).1)
  have old {t : Nat} (ht : t ∈ B) : g.e i t := by
    apply Classical.byContradiction
    intro n
    have eq := equalH08 (m1 i iw) (tw ht) (List.mem_append.mpr (.inl ks)) (de.mpr ⟨(f.mem.mp ht).2,n⟩) mk
    exact s.sep ks (eq ▸ (f.mem.mp ht).1)
  have isolated : ∃ a ∈ B, ∀ t ∈ B, ¬f.e a t := by
    apply f.iso B (f.nd s.nt i) (by change B.length = 7 at seven; omega)
    intro x hx a ha b hb ea eb
    exact free i iw x (tw hx) (f.ne (f.mem.mp hx).2) a (tw ha) b (tw hb)
      (f.mem.mp ha).2 ea (f.mem.mp hb).2 eb
  obtain ⟨a,ha,iso⟩ := isolated
  obtain ⟨j,jw,ij,aj⟩ := (reach a ha (good a ha)).2 i si
  have js := (List.mem_append.mp jw).resolve_right (fun jt => iso j (f.mem.mpr ⟨jt,ij⟩) aj)
  have other {t u : Nat} (ht : t ∈ B) (us : u ∈ S) (e : f.e t u) (ne : i ≠ u) : M.e u t := by
    apply de.mpr
    refine ⟨f.sym e, fun ge => ne ?_⟩
    exact equalH08 (s.ext t (f.mem.mp ht).1) si us (g.sym (old ht)) (g.sym ge)
  have ja := other ha js aj (f.ne ij)
  have gij : g.e i j := by
    apply Classical.byContradiction
    intro n
    have eq := equalH08 (m1 j jw) iw (tw ha) (de.mpr ⟨f.sym ij,fun e => n (g.sym e)⟩) ja
    exact s.sep si (eq.symm ▸ (f.mem.mp ha).1)
  have jn : j ∉ A := by
    intro h
    obtain ⟨u,us,e⟩ := needM j h
    have eq := equalH08 (m1 j jw) (List.mem_append.mpr (.inl us)) (tw ha) e ja
    exact s.sep us (eq.symm ▸ (f.mem.mp ha).1)
  have aa : a ∈ A := by
    have c := cap a (tw ha)
    have d2 : f.d a S = 2 := by
      by_cases h : f.d a S ≤ 1
      · exact (f.ne ij (equalH08 h si js (f.sym (f.mem.mp ha).2) aj)).elim
      · omega
    exact List.mem_filter.mpr ⟨tw ha,by simp [d2]⟩
  have uniq (t : Nat) (ht : t ∈ B) (ta : t ∈ A) : t = a := by
    obtain ⟨u,uw,iu,tu⟩ := (reach t ht (good t ht)).2 i si
    have sut := (List.mem_append.mp uw).resolve_right (by
      intro ut
      have hu : u ∈ B := f.mem.mpr ⟨ut,iu⟩
      have h := (reach u hu (good u hu)).1
      exact s.sep si ((equalH08 (Nat.le_of_eq h) ia ta (f.sym iu) (f.sym tu)).symm ▸ (f.mem.mp ht).1))
    have m := other ht sut tu (f.ne iu)
    have gu : g.e i u := by
      apply Classical.byContradiction
      intro n
      have eq := equalH08 (m1 u uw) iw (tw ht) (de.mpr ⟨f.sym iu,fun e => n (g.sym e)⟩) m
      exact s.sep si (eq.symm ▸ (f.mem.mp ht).1)
    have eq := s.mat i si u sut j js gu gij
    subst u
    exact equalH08 (m1 j jw) (tw ht) (tw ha) m ja
  refine ⟨j,js,gij,jn,a,ha,ja,aa,?_,fun t ht => ⟨uniq t ht,fun eq => eq.symm ▸ aa⟩⟩
  intro t ht u us e
  by_cases ne : i = u
  · exact Or.inl ne.symm
  have c := cap t (tw ht)
  have d2 : f.d t S = 2 := by
    by_cases h : f.d t S ≤ 1
    · exact (ne (equalH08 h si us (f.sym (f.mem.mp ht).2) e)).elim
    · omega
  have eq := uniq t ht (List.mem_filter.mpr ⟨tw ht,by simp [d2]⟩)
  subst t
  exact Or.inr ⟨equalH08 (m1 a (tw ha)) (List.mem_append.mpr (.inl us)) jw
    (M.sym (other ha us e ne)) (M.sym ja),rfl⟩
end Mine
