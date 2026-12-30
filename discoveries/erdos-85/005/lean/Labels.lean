import Orient

namespace Mine

-- destinationExclusion: cada entrada dst de una segunda fila
-- proporciona un camino original de dos pasos.
theorem dstEntryH04FR {g : Graph} {U : V} {x t a b : Nat}
    (no : ¬ ∃ z ∈ U, g.e x z ∧ g.e z t)
    (ha : a ∈ g.N x U) (hb : g.e a b) :
    TagH03.dst b ≠ TagH03.dst t := by
  intro he
  have eq : b = t := TagH03.dst.inj he
  subst b
  exact no ⟨a, (g.mem.mp ha).1, (g.mem.mp ha).2, hb⟩

-- Admite también filas restringidas por filtros o borrados.
theorem dstRowsH04FR {g : Graph} {U : V} {x t : Nat}
    (no : ¬ ∃ a ∈ U, g.e x a ∧ g.e a t)
    (R : Nat → V)
    (row : ∀ a ∈ g.N x U, ∀ b ∈ R a, g.e a b) :
    TagH03.dst t ∉ (g.N x U).flatMap
      (fun a => (R a).map TagH03.dst) := by
  intro h
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
  exact dstEntryH04FR no ha (row a ha b hb) he

-- La API parcial no expande C. La exclusión en billH03
-- vale para cualquier dominio B de los segundos pasos.
theorem destinationExclusionH04FR {g : Graph} {U : V} {x t : Nat}
    (no : ¬ ∃ a ∈ U, g.e x a ∧ g.e a t) (B : V) :
    TagH03.dst t ∉ billH03 g B (g.N x U)
      (fun _ => TagH03.dst) :=
  dstRowsH04FR no (fun a => g.N a B)
    (fun _ _ _ hb => (g.mem.mp hb).2)

-- Separa asimismo las fuentes directa y vía Z.
theorem newOldNeH04FR {g f : Graph} {x y a : Nat}
    (hxy : (diff f g).e x y) (hxa : g.e x a) : y ≠ a := by
  intro e
  subst a
  exact (de.mp hxy).2 hxa

-- lostCapacity: los destinos de lost y a son vecinos comunes
-- de dos vértices distintos de G. U puede incluir v.
theorem lostCapacityH04FR {g f : Graph} {U : V} {x y a t : Nat}
    (free : Free g U) (hy : y ∈ U) (ha : a ∈ U)
    (hxy : (diff f g).e x y) (hxa : g.e x a)
    (ht : t ∈ g.N y U) (hat : g.e a t) :
    ∀ s ∈ g.N y U, g.e a s → t = s := by
  intro s hs has
  obtain ⟨htu, hyt⟩ := g.mem.mp ht
  obtain ⟨hsu, hys⟩ := g.mem.mp hs
  exact secondStepUniqueH04T1 free hy ha htu hsu
    (newOldNeH04FR hxy hxa) hyt (g.sym hat) hys (g.sym has)

-- Marca concreta de las bajas desde Y o desde Z,
-- donde Z consta de los vecinos conservados de x en W.
def markH04FR (g f : Graph) (W Y : V) (x a t : Nat) : Bool :=
  decide (a ∈ Y ++ (g.N x W).filter (f.e x) ∧
    t ∈ W ∧ (diff g f).e a t)

-- Relación local para una incidencia de un alta xy.
inductive ChargeH04FR (g f : Graph) (W : V)
    (p : Nat → Nat → Bool) (v x y t : Nat) : TagH03 → Prop where
  | viaV (e : t = v) (gy : g.e y t) :
      ChargeH04FR g f W p v x y t (.viaV y)
  | direct (ht : t ∈ W) (d : (diff g f).e y t) (m : p y t) :
      ChargeH04FR g f W p v x y t (orientedH04 p y t)
  | viaZ (a : Nat) (ht : t ∈ W) (gy : g.e y t) (fy : f.e y t)
      (ha : a ∈ W) (ga : g.e x a) (fa : f.e x a)
      (d : (diff g f).e a t) (m : p a t) :
      ChargeH04FR g f W p v x y t (orientedH04 p a t)
  | lost (a : Nat) (ht : t ∈ W) (gy : g.e y t) (fy : f.e y t)
      (ha : a ∈ v :: W) (ga : g.e x a) (gat : g.e a t)
      (loss : a = v ∨ ¬ f.e x a)
      (cap : ∀ s ∈ g.N y (v :: W), g.e a s → t = s) :
      ChargeH04FR g f W p v x y t (.lost y a)
  | dst (ht : t ∈ W) (gy : g.e y t) (fy : f.e y t)
      (ne : t ≠ x)
      (no : ¬ ∃ a ∈ v :: W, g.e x a ∧ g.e a t)
      (excl : ∀ B : V, TagH03.dst t ∉
        billH03 g B (g.N x (v :: W)) (fun _ => TagH03.dst)) :
      ChargeH04FR g f W p v x y t (.dst t)

-- tagCoverage para cualquier marca que cubra las bajas pertinentes.
theorem coverageWithMarksH04FR {g f : Graph} {W Y : V}
    {v x y t : Nat} {p : Nat → Nat → Bool}
    (fg : Free g (v :: W)) (ff : Free f W)
    (hx : x ∈ W) (sub : Y ⊆ W)
    (hp : ∀ a ∈ Y ++ (g.N x W).filter (f.e x),
      ∀ b ∈ W, (diff g f).e a b → p a b)
    (hy : y ∈ Y) (hxy : (diff f g).e x y)
    (ht : t ∈ g.N y (v :: W)) :
    ∃ c, ChargeH04FR g f W p v x y t c := by
  obtain ⟨hu, gy⟩ := g.mem.mp ht
  rcases List.mem_cons.mp hu with e | hw
  · exact ⟨.viaV y, .viaV e gy⟩
  by_cases fy : f.e y t
  · by_cases path : ∃ a ∈ v :: W, g.e x a ∧ g.e a t
    · obtain ⟨a, ha, ga, gat⟩ := path
      have hyu : y ∈ v :: W := List.mem_cons.mpr (.inr (sub hy))
      have loss (hl : a = v ∨ ¬ f.e x a) :
          ChargeH04FR g f W p v x y t (.lost y a) :=
        .lost a hw gy fy ha ga gat hl
          (lostCapacityH04FR fg hyu ha hxy ga ht gat)
      rcases List.mem_cons.mp ha with av | aw
      · exact ⟨_, loss (.inl av)⟩
      by_cases fa : f.e x a
      · have d := markedDeletionH04T1 ff hx (sub hy) hw aw
          hxy gy fy ga fa gat
        have az : a ∈ (g.N x W).filter (f.e x) :=
          List.mem_filter.mpr ⟨g.mem.mpr ⟨aw, ga⟩, fa⟩
        have m := hp a (List.mem_append.mpr (.inr az)) t hw d
        exact ⟨orientedH04 p a t, .viaZ a hw gy fy aw ga fa d m⟩
      · exact ⟨_, loss (.inr fa)⟩
    · have ne : t ≠ x := by
        intro e
        subst t
        exact (de.mp hxy).2 (g.sym gy)
      exact ⟨.dst t, .dst hw gy fy ne path
        (destinationExclusionH04FR path)⟩
  · have d : (diff g f).e y t := de.mpr ⟨gy, fy⟩
    have m := hp y (List.mem_append.mpr (.inl hy)) t hw d
    exact ⟨orientedH04 p y t, .direct hw d m⟩

-- Especialización a fourDeletions con D = 4.
-- La cobertura local no necesita usar low ni el valor de D.
theorem tagCoverageH04FR {g f : Graph} {S T Y : V} {v x : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (_low : ∀ z ∈ S ++ T, 9 ≤ f.d z (S ++ T))
    (_D : edges (diff g f) (S ++ T) = 4)
    (hx : x ∈ S ++ T) (sub : Y ⊆ S ++ T) :
    ∀ y ∈ Y, (diff f g).e x y →
      ∀ t ∈ g.N y (v :: (S ++ T)),
        ∃ c, ChargeH04FR g f (S ++ T)
          (markH04FR g f (S ++ T) Y x) v x y t c := by
  intro y hy hxy t ht
  refine coverageWithMarksH04FR
    (p := markH04FR g f (S ++ T) Y x)
    o.free free hx sub ?_ hy hxy ht
  intro a ha b hb hd
  unfold markH04FR
  apply decide_eq_true
  exact ⟨ha, hb, hd⟩

end Mine
