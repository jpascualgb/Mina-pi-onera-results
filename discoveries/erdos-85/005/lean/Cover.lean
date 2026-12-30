import Edge
import SplitD

namespace Mine

/-!
Este archivo demuestra dos pasos condicionales: la elección de una baja
con ambos extremos en los bloques permitidos y la cobertura de los ocho
bloques. Las hipótesis que conectan esos pasos con `Original` y con los
emparejamientos siguen siendo obligaciones explícitas.
-/

theorem mapNodupH04T4 {α β : Type} (q : α → β) (xs : List α)
    (hn : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, q a = q b → a = b) :
    (xs.map q).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hna : a ∉ xs := (List.nodup_cons.mp hn).1
    have hnx : xs.Nodup := (List.nodup_cons.mp hn).2
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      have hab : a = b := hi a (by simp) b (by simp [hb]) he.symm
      apply hna
      simpa [hab] using hb
    · apply ih hnx
      intro b hb c hc he
      exact hi b (by simp [hb]) c (by simp [hc]) he

/- Si siete puntos están entre ocho extremos, no pueden existir dos
   extremos distintos fuera de los siete. -/
theorem oneOutsideH04T4 {α : Type} (A D : List α)
    (hn : A.Nodup) (hA : A.length = 7) (hD : D.length = 8)
    (sub : A ⊆ D) {p q : α}
    (hp : p ∈ D) (hq : q ∈ D) (hpa : p ∉ A) (hqa : q ∉ A) :
    p = q := by
  apply Classical.byContradiction
  intro hne
  have hn' : (p :: q :: A).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · simp [hne, hpa]
    · exact List.nodup_cons.mpr ⟨hqa, hn⟩
  have sub' : p :: q :: A ⊆ D := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hp
    · exact hq
    · exact sub hx
  have hb := hn'.length_le_of_subset sub'
  simp only [List.length_cons] at hb
  omega

/- `mate` representa el emparejamiento de bajas. La inclusión en D y la
   involución son hipótesis: aquí no se deducen del grafo original. -/
theorem choosePairH04T4 {α : Type} (A D : List α)
    (mate : α → α) (a0 : α)
    (hn : A.Nodup) (hA : A.length = 7) (hD : D.length = 8)
    (sub : A ⊆ D)
    (hend : ∀ a ∈ A, mate a ∈ D)
    (hinv : ∀ a ∈ A, mate (mate a) = a) :
    ∃ a ∈ A, mate a ∈ A ∧ a ≠ a0 ∧ mate a ≠ a0 := by
  have hout : ∀ a ∈ A, ∀ b ∈ A,
      mate a ∉ A → mate b ∉ A → a = b := by
    intro a ha b hb hma hmb
    have he : mate a = mate b :=
      oneOutsideH04T4 A D hn hA hD sub
        (hend a ha) (hend b hb) hma hmb
    calc
      a = mate (mate a) := (hinv a ha).symm
      _ = mate (mate b) := congrArg mate he
      _ = b := hinv b hb
  have hex : ∃ b, ∀ a ∈ A, mate a ∉ A → a = b := by
    by_cases h : ∃ a ∈ A, mate a ∉ A
    · obtain ⟨b, hb, hmb⟩ := h
      exact ⟨b, fun a ha hma => hout a ha b hb hma hmb⟩
    · refine ⟨a0, ?_⟩
      intro a ha hma
      exact False.elim (h ⟨a, ha, hma⟩)
  obtain ⟨b, hb⟩ := hex
  apply Classical.byContradiction
  intro hno
  have hsub : A ⊆ [a0, b, mate a0] := by
    intro a ha
    by_cases h1 : a = a0
    · simp [h1]
    by_cases h2 : a = b
    · simp [h2]
    have hma : mate a ∈ A := by
      apply Classical.byContradiction
      intro hm
      exact h2 (hb a ha hm)
    have h3 : mate a = a0 := by
      apply Classical.byContradiction
      intro hm
      exact hno ⟨a, ha, hma, h1, hm⟩
    have h4 : a = mate a0 := by
      calc
        a = mate (mate a) := (hinv a ha).symm
        _ = mate a0 := congrArg mate h3
    simp [h4]
  have hbound := hn.length_le_of_subset hsub
  simp only [List.length_cons, List.length_nil] at hbound
  omega

/- Aplicación a las bajas. `block` expresa que el único punto excluido
   puede estar en T_k; los demás puntos de A están en T_k' o T_j. -/
theorem deletionPairH04T4 {G F : Graph} {T A D : V}
    (mate : Nat → Nat) (a0 k' j : Nat)
    (hn : A.Nodup) (hA : A.length = 7) (hD : D.length = 8)
    (sub : A ⊆ D)
    (hend : ∀ a ∈ A, mate a ∈ D)
    (hinv : ∀ a ∈ A, mate (mate a) = a)
    (edge : ∀ a ∈ A, G.e a (mate a) ∧ ¬F.e a (mate a))
    (block : ∀ a ∈ A, a ≠ a0 →
      a ∈ G.N k' T ∨ a ∈ G.N j T) :
    ∃ y ∈ A, ∃ z ∈ A,
      (y ∈ G.N k' T ∨ y ∈ G.N j T) ∧
      (z ∈ G.N k' T ∨ z ∈ G.N j T) ∧
      G.e y z ∧ ¬F.e y z := by
  obtain ⟨y, hy, hmy, hne, hmne⟩ :=
    choosePairH04T4 A D mate a0 hn hA hD sub hend hinv
  exact ⟨y, hy, mate y, hmy, block y hy hne,
    block (mate y) hmy hmne, (edge y hy).1, (edge y hy).2⟩

/- Cobertura real por capacidad.

   `assign` es la obligación de demostrar que cada vecino original de y
   en T pertenece a un bloque distinto de T_k. En la argumentación
   propuesta esto requiere excluir tanto U como T_k. `degree` requiere
   demostrar que y tiene exactamente ocho vecinos originales en T.
   Ninguna de esas dos obligaciones se presupone demostrada aquí. -/
theorem blockCoverageH04T4 {G : Graph} {v y k : Nat} {S T R : V}
    (o : Original G v S T 9)
    (sep : ∀ i ∈ S, i ∉ T)
    (ndT : T.Nodup)
    (hy : y ∈ T)
    (hR : R.length = 8)
    (_Rin : ∀ d ∈ R, d ∈ S)
    (Rall : ∀ d ∈ S, d ≠ k → d ∈ R)
    (degree : G.d y T = 8)
    (assign : ∀ t ∈ G.N y T,
      ∃ d ∈ S, d ≠ k ∧ G.e d t) :
    ∀ d ∈ S, d ≠ k → ∃ t ∈ G.N d T, G.e y t := by
  let owner (t : Nat) : Nat :=
    if ht : t ∈ G.N y T then Classical.choose (assign t ht) else 0
  have spec : ∀ t ∈ G.N y T,
      owner t ∈ S ∧ owner t ≠ k ∧ G.e (owner t) t := by
    intro t ht
    dsimp [owner]
    rw [dite_eq_left ht]
    exact Classical.choose_spec (assign t ht)
  have injective : ∀ a ∈ G.N y T, ∀ b ∈ G.N y T,
      owner a = owner b → a = b := by
    intro a ha b hb he
    have hsa := spec a ha
    have hsb := spec b hb
    have hay := (G.mem.mp ha).2
    have hby := (G.mem.mp hb).2
    have hat := (G.mem.mp ha).1
    have hbt := (G.mem.mp hb).1
    have hyd : y ≠ owner a := by
      intro eq
      apply sep (owner a) hsa.1
      simpa [eq] using hy
    have hdb : G.e (owner a) b := by
      simpa [he] using hsb.2.2
    exact o.free y (by simp [hy])
      (owner a) (by simp [hsa.1]) hyd
      a (by simp [hat]) b (by simp [hbt])
      hay hsa.2.2 hby hdb
  have hn : ((G.N y T).map owner).Nodup :=
    mapNodupH04T4 owner (G.N y T) (G.nd ndT y) injective
  have hsub : (G.N y T).map owner ⊆ R := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
    exact Rall (owner t) (spec t ht).1 (spec t ht).2.1
  intro d hd hdk
  have hdr : d ∈ R := Rall d hd hdk
  have hm : d ∈ (G.N y T).map owner := by
    apply Classical.byContradiction
    intro hnot
    have hn' : (d :: (G.N y T).map owner).Nodup :=
      List.nodup_cons.mpr ⟨hnot, hn⟩
    have hs' : d :: (G.N y T).map owner ⊆ R := by
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hdr
      · exact hsub ha
    have hb := hn'.length_le_of_subset hs'
    simp only [List.length_cons, List.length_map] at hb
    change (G.N y T).length = 8 at degree
    omega
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  have htT : t ∈ T := (G.mem.mp ht).1
  have hyt : G.e y t := (G.mem.mp ht).2
  have hdt : G.e d t := by
    simpa [he] using (spec t ht).2.2
  exact ⟨t, G.mem.mpr ⟨htT, hdt⟩, hyt⟩

/- Ensamblaje de DataH03. Las hipótesis de selección, cobertura y
   adyacencia deben obtenerse por separado; este lema no demuestra la
   reducción estructural ni el lema de emparejamientos. -/
theorem dataH04T4 {G F : Graph} {S T : V} {k y z k' j s u : Nat}
    (hy : y ∈ T)
    (hk' : k' ∈ S) (hj : j ∈ S) (hs : s ∈ S) (hu : u ∈ S)
    (huk : u ≠ k) (huk' : u ≠ k') (huj : u ≠ j)
    (hz : z ∈ G.N k' T ∨ z ∈ G.N j T)
    (hyz : G.e y z) (hdel : ¬F.e y z)
    (hys : F.e y s) (hsu : G.e s u)
    (cover : ∀ d ∈ S, d ≠ k → ∃ t ∈ G.N d T, G.e y t) :
    DataH03 G F S T k := by
  exact ⟨y, hy, z, k', j, s, u, hk', hj, hs, hu,
    huk, huk', huj, hz, hyz, hdel, hys, hsu, cover⟩

end Mine
