import MarksB
import JoinE
namespace Mine

def retainedH04T2 (g f : Graph) (a b : Nat) : Prop :=
  g.e a b ∧ f.e a b

def singleMarkH04T2 (g f : Graph) (x y a b : Nat) : Prop :=
  a = y ∨ (retainedH04T2 g f x a ∧ retainedH04T2 g f y b)

/-- Una baja no puede tener las dos orientaciones marcadas por una sola alta. -/
theorem singleNoDoubleH04T2
    (g f : Graph) (U : V) (x y a b : Nat)
    (free : Free g U)
    (hx : x ∈ U) (hy : y ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hxy : x ≠ y) (hab : g.e a b)
    (h₁ : singleMarkH04T2 g f x y a b)
    (h₂ : singleMarkH04T2 g f x y b a) :
    False := by
  rcases h₁ with hay | ⟨hxa, hyb⟩
  · subst a
    rcases h₂ with hby | ⟨_, hyy⟩
    · subst b
      exact (g.ne hab) rfl
    · exact (g.ne hyy.1) rfl
  · rcases h₂ with hby | ⟨hxb, hya⟩
    · subst b
      exact (g.ne hyb.1) rfl
    · have eq : a = b :=
        free x hx y hy hxy a ha b hb hxa.1 hya.1 hxb.1 hyb.1
      exact (g.ne hab) eq

def pairMarkH04T2 (g f : Graph) (x y z a b : Nat) : Prop :=
  (a = y ∨ a = z) ∨
    (retainedH04T2 g f x a ∧
      (retainedH04T2 g f y b ∨ retainedH04T2 g f z b))

/-- Una doble mixta con extremo `y` exige que `yz` se conserve. -/
theorem mixedNeedsLinkH04T2
    (g f : Graph) (x y z b : Nat)
    (hby : b ≠ y) (hbz : b ≠ z)
    (mark : pairMarkH04T2 g f x y z b y) :
    retainedH04T2 g f y z := by
  rcases mark with h | ⟨_, h⟩
  · rcases h with h | h
    · exact False.elim (hby h)
    · exact False.elim (hbz h)
  · rcases h with hyy | hzy
    · exact False.elim ((g.ne hyy.1) rfl)
    · exact ⟨g.sym hzy.1, f.sym hzy.2⟩

/-- Los dos enlaces consumidos por una doble interna proceden de altas distintas. -/
theorem internalDifferentSourcesH04T2
    (g f : Graph) (U : V) (x u w a b : Nat)
    (free : Free g U)
    (hx : x ∈ U) (hu : u ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hxu : x ≠ u) (hab : g.e a b)
    (hxa : retainedH04T2 g f x a)
    (hxb : retainedH04T2 g f x b)
    (hua : retainedH04T2 g f u a)
    (hwb : retainedH04T2 g f w b) :
    u ≠ w := by
  intro eq
  subst w
  have e : a = b :=
    free x hx u hu hxu a ha b hb hxa.1 hua.1 hxb.1 hwb.1
  exact (g.ne hab) e

/-- Un vértice de `Z` no puede consumir enlaces de dos altas distintas. -/
theorem linksAtMostOneSourceH04T2
    (g f : Graph) (U : V) (x a y z : Nat)
    (free : Free f U)
    (hx : x ∈ U) (ha : a ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxa : retainedH04T2 g f x a)
    (hxy : f.e x y) (hxz : f.e x z)
    (hya : retainedH04T2 g f y a)
    (hza : retainedH04T2 g f z a) :
    y = z := by
  exact free x hx a ha (g.ne hxa.1) y hy z hz
    hxy (f.sym hya.2) hxz (f.sym hza.2)

/-- Un vecino común ya existente excluye otro enlace hacia `Z`. -/
theorem sharedNeighborExcludesLinkH04T2
    (g : Graph) (U : V) (x y v a : Nat)
    (free : Free g U)
    (hx : x ∈ U) (hy : y ∈ U) (hv : v ∈ U) (ha : a ∈ U)
    (hxy : x ≠ y) (hav : a ≠ v)
    (hxv : g.e x v) (hyv : g.e y v) (hxa : g.e x a) :
    ¬ g.e y a := by
  intro hya
  exact hav (free x hx y hy hxy a ha v hv hxa hya hxv hyv)

/-
Obligaciones pendientes: construir las listas de marcas y enlaces, demostrar
su inyectividad y las cotas cardinales, y obtener las premisas single, full
y two de matchingH03 mediante marksH03. Los lemas anteriores no establecen
esas premisas ni la conclusión de matchingH03.
-/

end Mine
