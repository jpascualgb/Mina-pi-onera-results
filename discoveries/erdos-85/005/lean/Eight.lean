import FilterH02
namespace Mine

theorem oddH03 (L : V) (p : Nat → Nat) (nd : L.Nodup)
    (odd : L.length % 2 = 1) (cl : ∀ w ∈ L, p w ∈ L)
    (r : ∀ w ∈ L, p (p w) = w) : ∃ w ∈ L, p w = w := by
  let H : Graph := {
    e := fun x y => decide (p x = y ∧ p y = x ∧ x ≠ y)
    sym := by
      intro x y h
      simp only [decide_eq_true_eq] at h ⊢
      exact ⟨h.2.1,h.1,Ne.symm h.2.2⟩
    irr := by intro x; simp }
  have E (x y : Nat) : H.e x y ↔ p x = y ∧ p y = x ∧ x ≠ y := by simp [H]
  obtain ⟨w,hw,h⟩ := H.iso L nd odd (by
    intro x _ a _ b _ ha hb
    exact ((E x a).mp ha).1.symm.trans ((E x b).mp hb).1)
  refine ⟨w,hw,?_⟩
  apply Classical.byContradiction
  intro n
  exact h (p w) (cl w hw) ((E w (p w)).mpr ⟨rfl,r w hw,Ne.symm n⟩)

structure EdgesH03 (G F : Graph) (S T : V) : Prop where
  sep : ∀ i ∈ S, i ∉ T
  dis : ∀ i ∈ S, ∀ j ∈ S, ∀ t ∈ G.N i T, t ∈ G.N j T → i = j
  keep : ∀ i ∈ S, ∀ t ∈ S ++ T, G.e i t → F.e i t
  low : ∀ y ∈ T, ∀ a ∈ T, ∀ b ∈ T, G.e y a → G.e y b →
    ¬F.e y a → ¬F.e y b → a = b

def DataH03 (G F : Graph) (S T : V) (k : Nat) : Prop :=
  ∃ y ∈ T, ∃ z k' j s u, k' ∈ S ∧ j ∈ S ∧ s ∈ S ∧ u ∈ S ∧
    u ≠ k ∧ u ≠ k' ∧ u ≠ j ∧ (z ∈ G.N k' T ∨ z ∈ G.N j T) ∧
    G.e y z ∧ ¬F.e y z ∧ F.e y s ∧ G.e s u ∧
    ∀ d ∈ S, d ≠ k → ∃ t ∈ G.N d T, G.e y t

def SquareH03 (F : Graph) (A : V) : Prop :=
  ∃ y ∈ A, ∃ s ∈ A, ∃ u ∈ A, ∃ t ∈ A,
    y ≠ u ∧ s ≠ t ∧ F.e y s ∧ F.e s u ∧ F.e u t ∧ F.e t y

theorem cycleH03 {G F : Graph} {S T : V} {k : Nat}
    (h : EdgesH03 G F S T) (w : DataH03 G F S T k) :
    SquareH03 F (S ++ T) := by
  obtain ⟨y,hy,z,k',j,s,u,hk,hj,hs,hu,nk,np,nj,hz,yz,nz,ys,su,cov⟩ := w
  obtain ⟨t,ht,yt⟩ := cov u hu nk
  obtain ⟨mt,ut⟩ := G.mem.mp ht
  have fy : F.e y t := by
    apply Classical.byContradiction
    intro n
    have mz : z ∈ T := hz.elim (fun a => (G.mem.mp a).1) (fun b => (G.mem.mp b).1)
    have e := h.low y hy t mt z mz yt yz n nz
    subst z
    exact hz.elim (fun a => np (h.dis u hu k' hk t ht a))
      (fun b => nj (h.dis u hu j hj t ht b))
  have l {i : Nat} (hi : i ∈ S) : i ∈ S ++ T := List.mem_append.mpr (.inl hi)
  have r {i : Nat} (hi : i ∈ T) : i ∈ S ++ T := List.mem_append.mpr (.inr hi)
  exact ⟨y,r hy,s,l hs,u,l hu,t,r mt,
    fun e => h.sep u hu (e ▸ hy),fun e => h.sep s hs (e.symm ▸ mt),
    ys,h.keep s hs u (l hu) su,h.keep u hu t (r mt) ut,F.sym fy⟩

theorem eightH03 {G F : Graph} {S T : V} (K L : V) (p : Nat → Nat)
    (h : EdgesH03 G F S T) (no4 : ¬SquareH03 F (S ++ T))
    (pos : ∀ k ∈ K, DataH03 G F S T k)
    (nd : L.Nodup) (odd : L.length % 2 = 1)
    (cl : K = [] → ∀ w ∈ L, p w ∈ L)
    (r : K = [] → ∀ w ∈ L, p (p w) = w)
    (n : K = [] → ∀ w ∈ L, p w ≠ w) : False := by
  by_cases e : K = []
  · obtain ⟨w,hw,he⟩ := oddH03 L p nd odd (cl e) (r e)
    exact n e w hw he
  · obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil K e
    exact no4 (cycleH03 h (pos k hk))

end Mine
