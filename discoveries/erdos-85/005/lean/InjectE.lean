import Labels

namespace Mine

def tagKindH04INJ1 : TagH03 → Nat
  | .viaV _ => 0
  | .cut _ => 1
  | .dup _ => 1
  | .lost _ _ => 2
  | .dst _ => 3

@[simp] theorem tagKindOrientedH04INJ1
    (p : Nat → Nat → Bool) (a t : Nat) :
    tagKindH04INJ1 (orientedH04 p a t) = 1 := by
  simp only [orientedH04]
  split <;> rfl

/-
La clasificación es una hipótesis sobre cada incidencia. En las dos
clases de baja se utiliza la misma función orientedH04.
-/
inductive IncidenceH04INJ1
    (g f : Graph) (W : V) (v x y t : Nat)
    (p : Nat → Nat → Bool) : TagH03 → Prop where
  | viaV (ht : t = v) :
      IncidenceH04INJ1 g f W v x y t p (.viaV y)
  | direct (hdel : (diff g f).e y t) (hmark : p y t) :
      IncidenceH04INJ1 g f W v x y t p (orientedH04 p y t)
  | viaZ (ht : t ∈ W) (hret : f.e y t)
      (a : Nat) (ha : a ∈ W)
      (hgxa : g.e x a) (hfxa : f.e x a)
      (hdel : (diff g f).e a t) (hmark : p a t) :
      IncidenceH04INJ1 g f W v x y t p (orientedH04 p a t)
  | lost (ht : t ∈ W) (hret : f.e y t)
      (a : Nat) (ha : a ∈ v :: W)
      (hgxa : g.e x a) (hgat : g.e a t)
      (hlost : a = v ∨ ¬ f.e x a) :
      IncidenceH04INJ1 g f W v x y t p (.lost y a)
  | dst (ht : t ∈ W) (hret : f.e y t)
      (hnopath : ∀ a ∈ v :: W, ¬ (g.e x a ∧ g.e a t)) :
      IncidenceH04INJ1 g f W v x y t p (.dst t)

theorem retainedSourceUniqueH04INJ1
    {g f : Graph} {W : V} {x y z t : Nat}
    (free : Free f W)
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (ht : t ∈ W)
    (hxy : (diff f g).e x y) (hxz : (diff f g).e x z)
    (hgyt : g.e y t) (hfyt : f.e y t) (hfzt : f.e z t) :
    y = z := by
  apply Classical.byContradiction
  intro hyz
  have hxt : x ≠ t := by
    intro h
    subst t
    exact (de.mp hxy).2 (g.sym hgyt)
  have heq : x = t :=
    free y hy z hz hyz x hx t ht
      (f.sym (de.mp hxy).1) (f.sym (de.mp hxz).1) hfyt hfzt
  exact hxt heq

/-
Obligación del llamador: proporcionar una clasificación para cada
incidencia. Este lema no supone inyectividad ni una cota sobre bajas.
-/
theorem incidenceInjectiveH04INJ1
    {g f : Graph} {W : V} {v x y z t s : Nat}
    {p : Nat → Nat → Bool} {q r : TagH03}
    (freeG : Free g (v :: W)) (freeF : Free f W)
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (ht : t ∈ v :: W) (hs : s ∈ v :: W)
    (hxy : (diff f g).e x y) (hxz : (diff f g).e x z)
    (hgyt : g.e y t) (hgzs : g.e z s)
    (hc : IncidenceH04INJ1 g f W v x y t p q)
    (hd : IncidenceH04INJ1 g f W v x z s p r)
    (heq : q = r) :
    y = z ∧ t = s := by
  have hk := congrArg tagKindH04INJ1 heq
  cases hc <;> cases hd <;>
    (try simp only [tagKindOrientedH04INJ1] at hk) <;>
    (try simp [tagKindH04INJ1] at hk)
  case viaV.viaV htv hsv =>
    have hyz : y = z := by
      simpa only [TagH03.viaV.injEq] using heq
    exact ⟨hyz, htv.trans hsv.symm⟩
  case direct.direct hdel hp hdel' hp' =>
    exact orientInjectH04 hp hp' heq
  case direct.viaZ hdel hp hsw hfzs a ha hgxa hfxa hdat hpa =>
    have pair := orientInjectH04 hp hpa heq
    have hgxy : g.e x y := by
      simpa [pair.1] using hgxa
    exact False.elim ((de.mp hxy).2 hgxy)
  case viaZ.direct htw hfyt a ha hgxa hfxa hdat hpa hdel hp =>
    have pair := orientInjectH04 hpa hp heq
    have hgxz : g.e x z := by
      simpa [pair.1] using hgxa
    exact False.elim ((de.mp hxz).2 hgxz)
  case viaZ.viaZ htw hfyt a ha hgxa hfxa hdat hpa
      hsw hfzs b hb hgxb hfxb hdbs hpb =>
    have pair := orientInjectH04 hpa hpb heq
    have hfzt : f.e z t := by
      rw [pair.2]
      exact hfzs
    exact ⟨retainedSourceUniqueH04INJ1 freeF hx hy hz htw
      hxy hxz hgyt hfyt hfzt, pair.2⟩
  case lost.lost htw hfyt a ha hgxa hgat hlost
      hsw hfzs b hb hgxb hgbs hlost' =>
    have pair : y = z ∧ a = b := by
      simpa only [TagH03.lost.injEq] using heq
    rcases pair with ⟨rfl, rfl⟩
    have hya : y ≠ a := by
      intro h
      apply (de.mp hxy).2
      simpa [h] using hgxa
    have hyW : y ∈ v :: W := by
      simp [hy]
    have hts : t = s :=
      freeG y hyW a ha hya t ht s hs hgyt hgat hgzs hgbs
    exact ⟨rfl, hts⟩
  case dst.dst htw hfyt hnopath hsw hfzs hnopath' =>
    have hts : t = s := by
      simpa only [TagH03.dst.injEq] using heq
    have hfzt : f.e z t := by
      rw [hts]
      exact hfzs
    exact ⟨retainedSourceUniqueH04INJ1 freeF hx hy hz htw
      hxy hxz hgyt hfyt hfzt, hts⟩

theorem projectH04 {g f : Graph} {W : V} {v x y t : Nat}
    {p : Nat → Nat → Bool} {q : TagH03}
    (h : ChargeH04FR g f W p v x y t q) :
    IncidenceH04INJ1 g f W v x y t p q := by
  cases h with
  | viaV e _ => exact .viaV e
  | direct _ d m => exact .direct d m
  | viaZ a ht _ fy ha ga fa d m => exact .viaZ ht fy a ha ga fa d m
  | lost a ht _ fy ha ga gt hl _ => exact .lost ht fy a ha ga gt hl
  | dst ht _ fy _ no _ => exact .dst ht fy (fun a ha h => no ⟨a,ha,h⟩)

theorem assignmentH04 {g f : Graph} {W Y : V} {v x : Nat}
    (fg : Free g (v :: W)) (ff : Free f W)
    (hx : x ∈ W) (sub : Y ⊆ W)
    (gain : ∀ y ∈ Y, (diff f g).e x y) :
    ∃ c : Nat → Nat → TagH03,
      (∀ y ∈ Y, ∀ t ∈ g.N y (v :: W),
        ChargeH04FR g f W (markH04FR g f W Y x) v x y t (c y t)) ∧
      (∀ y ∈ Y, ∀ t ∈ g.N y (v :: W), ∀ z ∈ Y, ∀ s ∈ g.N z (v :: W),
        c y t = c z s → y = z ∧ t = s) := by
  have H (y t : Nat) : ∃ c, y ∈ Y → t ∈ g.N y (v :: W) →
      ChargeH04FR g f W (markH04FR g f W Y x) v x y t c := by
    by_cases h : y ∈ Y ∧ t ∈ g.N y (v :: W)
    · obtain ⟨c,hc⟩ := coverageWithMarksH04FR
        (p := markH04FR g f W Y x) fg ff hx sub
        (fun _ ha _ hb hd => decide_eq_true ⟨ha,hb,hd⟩) h.1 (gain y h.1) h.2
      exact ⟨c,fun _ _ => hc⟩
    · exact ⟨.viaV y,fun a b => False.elim (h ⟨a,b⟩)⟩
  refine ⟨fun y t => Classical.choose (H y t),fun y hy t ht =>
    Classical.choose_spec (H y t) hy ht,?_⟩
  intro y hy t ht z hz s hs eq
  exact incidenceInjectiveH04INJ1 fg ff hx (sub hy) (sub hz)
    (g.mem.mp ht).1 (g.mem.mp hs).1 (gain y hy) (gain z hz)
    (g.mem.mp ht).2 (g.mem.mp hs).2
    (projectH04 (Classical.choose_spec (H y t) hy ht))
    (projectH04 (Classical.choose_spec (H z s) hz hs)) eq

end Mine
