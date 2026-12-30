import BridgeEightX
namespace Mine
open Graph
private theorem eqY (g : Graph) {x a b : Nat} {U : V}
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

set_option maxHeartbeats 6000000 in
theorem excludeLastH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (eight : (doublesH03 f S (S++T)).length = 8)
    (ne : doublesH03 f S S ≠ []) : False := by
  let A := doublesH03 f S (S++T)
  let W := zeros85 f S (S++T)
  let M := diff f g
  have src : Source g S T 7 := sourceOf (m:=7) o
  have sw {s : Nat} (h : s ∈ S) : s ∈ S++T := List.mem_append.mpr (.inl h)
  have tw {t : Nat} (h : t ∈ T) : t ∈ S++T := List.mem_append.mpr (.inr h)
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨k,sk,i,si,kn,ia,ik,off,full,paired⟩ := saturationLastH08 o free low four eight ne
  have mode : A.length = 9 ∨ (∃ w ∈ S, w ∉ A ∧ 0 < M.d w S) :=
    Or.inr ⟨k,sk,kn,M.pos si (M.sym ik)⟩
  have charge := chargedH08I o free low four mode
  have allG (b : Nat) (ba : b ∈ A) (t : Nat) (ht : t ∈ f.N b T) : f.d t W = 1 :=
    ((balanceEight o free low four eight).2.2 b ba t ht).1
  have good := allG i ia
  obtain ⟨j,sj,ij,jn,a,ha,ja,ax,only,uniq⟩ :=
    parityBlockH08 o free low four si (eq_of_beq (List.mem_filter.mp ia).2) good
  have size (s : Nat) (ss : s ∈ S) (nk : s ≠ k) : g.d s T = 7 := by
    obtain ⟨u,us,su⟩ := paired s ss nk
    have q := full s ss
    rw [g.add] at q
    have p := g.pos us su
    have l := g.one src.ns (src.mat s ss)
    omega
  have avoidAll (s : Nat) (ss : s ∈ S) (ni : s ≠ i) (nj : s ≠ j) (nk : s ≠ k) :
      ∀ z ∈ T, z ∈ A → ¬g.e s z := by
    have avoid (t : Nat) (ht : t ∈ (f.N i T).filter (fun t => f.d t W == 1))
        (u : Nat) (us : u ∈ S) (tu : f.e t u) (su : f.e s u) : False := by
      rcases only t (List.mem_filter.mp ht).1 u us tu with ui|⟨uj,_⟩
      · subst u
        by_cases e : g.e i s
        · exact nj (src.mat i si s ss j sj e ij)
        · exact nk (eqY M (bd i (sw si)).1 (sw ss) (sw sk) (de.mpr ⟨f.sym su,e⟩) ik)
      · subst u
        by_cases e : g.e j s
        · exact ni (src.mat j sj s ss i si e (g.sym ij))
        · have at0 := (f.mem.mp ha).1
          have eq := eqY M (bd j (sw sj)).1 (sw ss) (List.mem_append.mpr (.inr at0))
            (de.mpr ⟨f.sym su,e⟩) ja
          exact src.sep ss (eq.symm ▸ at0)
    have h := outsideH08I o free low four si ss ia mode avoid
    have allgood : ((f.N i T).filter (fun t => f.d t W == 1)) = f.N i T :=
      List.filter_eq_self.mpr fun t ht => beq_iff_eq.mpr (good t ht)
    have seven := (goodBlockH08 o free low four i ia).1
    change ((f.N i T).filter (fun t => f.d t W == 1)).length +
      (doublesH03 f S (g.N s T)).length ≤ g.d s T at h
    rw [allgood,seven] at h
    intro z zt za sz
    have hz : z ∈ doublesH03 f S (g.N s T) :=
      List.mem_filter.mpr ⟨g.mem.mpr ⟨zt,sz⟩,(List.mem_filter.mp za).2⟩
    have := List.length_pos_of_mem hz
    rw [size s ss nk] at h
    omega
  have onlyI (s : Nat) (ss : s ∈ S) (sa : s ∈ A) : s = i := by
    by_cases h : s = i
    · exact h
    have nj : s ≠ j := by intro e; subst s; exact jn sa
    have nk : s ≠ k := by intro e; subst s; exact kn sa
    obtain ⟨_,_,_,_,b,hb,_,bx,_⟩ :=
      parityBlockH08 o free low four ss (eq_of_beq (List.mem_filter.mp sa).2) (allG s sa)
    obtain ⟨bt,sb⟩ := f.mem.mp hb
    have old : g.e s b := by
      apply Classical.byContradiction
      intro n
      have m := M.pos bt (show M.e s b from de.mpr ⟨sb,n⟩)
      have bound : M.d s (S++T) ≤ 1 := (bd s (sw ss)).1
      rw [M.add] at bound
      have two : f.d s S = 2 := eq_of_beq (List.mem_filter.mp sa).2
      have l := g.one src.ns (src.mat s ss)
      have q := bal g f s S
      unfold M at m bound
      omega
    exact (avoidAll s ss h nj nk b bt bx old).elim
  have seven : (doublesH03 f S T).length = 7 := by
    have sub : doublesH03 f S S ⊆ [i] := by
      intro s hs
      obtain ⟨ss,d2⟩ := List.mem_filter.mp hs
      exact List.mem_singleton.mpr (onlyI s ss (List.mem_filter.mpr ⟨sw ss,d2⟩))
    have nd : (doublesH03 f S S).Nodup := src.ns.filter _
    have l : (doublesH03 f S S).length ≤ 1 := nd.length_le_of_subset sub
    have p := List.length_pos_of_mem (show i ∈ doublesH03 f S S from
      List.mem_filter.mpr ⟨si,(List.mem_filter.mp ia).2⟩)
    have q : (doublesH03 f S S).length + (doublesH03 f S T).length = 8 := by
      simpa only [doublesH03,List.filter_append,List.length_append] using eight
    omega
  obtain ⟨back,pair⟩ := sevenEndsH08 o free low four seven
  obtain ⟨y,hy,z,hz,ny,nz,yz,del⟩ := pair a
  obtain ⟨yt,y2⟩ := List.mem_filter.mp hy
  obtain ⟨zt,z2⟩ := List.mem_filter.mp hz
  have ya : y ∈ A := List.mem_filter.mpr ⟨tw yt,y2⟩
  have za : z ∈ A := List.mem_filter.mpr ⟨tw zt,z2⟩
  have niz : ¬g.e i z := by
    intro e
    have fz := (edgeInputsH03 o free (fun x hx => (bd x hx).2) nb).1.keep i si z (tw zt) e
    exact nz ((uniq z (f.mem.mpr ⟨zt,fz⟩)).mp za)
  have need : 0 < M.d y S := by
    have d2 : f.d y S = 2 := eq_of_beq y2
    have q := bal g f y S
    have l := src.ext y yt
    unfold M
    omega
  obtain ⟨s,ss,ys⟩ := M.get need
  have ni : s ≠ i := by
    intro e
    subst s
    exact src.sep sk ((eqY M (bd i (sw si)).1 (sw sk) (tw yt) ik (M.sym ys)).symm ▸ yt)
  have nk : s ≠ k := by
    intro e
    subst s
    exact src.sep si ((eqY M (bd k (sw sk)).1 (sw si) (tw yt) (M.sym ik) (M.sym ys)).symm ▸ yt)
  have nj : s ≠ j := by
    intro e
    subst s
    exact ny (eqY M (bd j (sw sj)).1 (tw yt) (tw (f.mem.mp ha).1) (M.sym ys) ja)
  obtain ⟨u,us,su⟩ := paired s ss nk
  have ui : u ≠ i := by intro e; subst u; exact nj (src.mat i si s ss j sj (g.sym su) ij)
  have uj : u ≠ j := by intro e; subst u; exact ni (src.mat j sj s ss i si (g.sym su) (g.sym ij))
  have uk : u ≠ k := by intro e; subst u; exact off s ss (g.sym su)
  exact sevenSlotsH08 o free low four eight charge back si ia yt ya zt za yz del niz
    ss us ui (de.mp ys).1 su (avoidAll u us ui uj uk z zt za)
end Mine
