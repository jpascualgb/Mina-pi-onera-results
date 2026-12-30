import MarksB
import JoinE

namespace Mine

theorem retainedSourcesDisjointH04T1
    {g f : Graph} {U : V} {x y z t : Nat}
    (free : Free f U)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (ht : t ∈ U)
    (hyz : y ≠ z)
    (hxy : (diff f g).e x y) (hxz : (diff f g).e x z)
    (hgyt : g.e y t) (hfyt : f.e y t) (hfzt : f.e z t) :
    False := by
  have hnot : ¬ g.e x y := (de.mp hxy).2
  have hxt : x ≠ t := by
    intro h
    subst t
    exact hnot (g.sym hgyt)
  have heq : x = t :=
    free y hy z hz hyz x hx t ht
      (f.sym (de.mp hxy).1) (f.sym (de.mp hxz).1) hfyt hfzt
  exact hxt heq

/-
Un destino distinto de x determina de forma única el vecino intermedio
de un camino de dos pasos en g.
-/
theorem secondStepUniqueH04T1
    {g : Graph} {U : V} {x t a b : Nat}
    (free : Free g U)
    (hx : x ∈ U) (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hxt : x ≠ t)
    (hxa : g.e x a) (hat : g.e a t)
    (hxb : g.e x b) (hbt : g.e b t) :
    a = b :=
  free x hx t ht hxt a ha b hb hxa (g.sym hat) hxb (g.sym hbt)

/-
Si xy es un alta y yt se conserva, un camino x-a-t de g debe perder
una de sus dos aristas en f. En particular, si xa se conserva, at es
una baja. Esto justifica la clase de marcas orientadas desde Z.
-/
theorem retainedPathConflictH04T1
    {g f : Graph} {U : V} {x y t a : Nat}
    (free : Free f U)
    (hx : x ∈ U) (hy : y ∈ U) (ht : t ∈ U) (ha : a ∈ U)
    (hxy : (diff f g).e x y)
    (hgyt : g.e y t) (hfyt : f.e y t)
    (hgxa : g.e x a) (hfxa : f.e x a) (hfat : f.e a t) :
    False := by
  have hnot : ¬ g.e x y := (de.mp hxy).2
  have hxt : x ≠ t := by
    intro h
    subst t
    exact hnot (g.sym hgyt)
  have hya : y = a :=
    free x hx t ht hxt y hy a ha
      (de.mp hxy).1 (f.sym hfyt) hfxa (f.sym hfat)
  subst a
  exact hnot hgxa

theorem markedDeletionH04T1
    {g f : Graph} {U : V} {x y t a : Nat}
    (free : Free f U)
    (hx : x ∈ U) (hy : y ∈ U) (ht : t ∈ U) (ha : a ∈ U)
    (hxy : (diff f g).e x y)
    (hgyt : g.e y t) (hfyt : f.e y t)
    (hgxa : g.e x a) (hfxa : f.e x a) (hgat : g.e a t) :
    (diff g f).e a t := by
  apply de.mpr
  refine ⟨hgat, ?_⟩
  intro hfat
  exact retainedPathConflictH04T1 free hx hy ht ha hxy hgyt hfyt
    hgxa hfxa hfat

-- Use the same ordered representative for both orientations.
-- The second orientation gets a distinct tag exactly when the reverse is marked.
def orientedH04 (marked : Nat → Nat → Bool) (a t : Nat) : TagH03 :=
  let e := (min a t, max a t)
  if t < a ∧ marked t a then TagH03.dup e else TagH03.cut e

theorem orientInjectH04 {p : Nat → Nat → Bool} {a t b s : Nat}
    (h : p a t) (k : p b s) (eq : orientedH04 p a t = orientedH04 p b s) :
    a = b ∧ t = s := by
  let key : TagH03 → Nat × Nat := fun z => match z with
    | TagH03.cut e => e
    | TagH03.dup e => e
    | _ => (0,0)
  have read (x y : Nat) : key (orientedH04 p x y) = (min x y,max x y) := by
    simp only [orientedH04]
    split <;> rfl
  have pair := congrArg key eq
  rw [read,read,Prod.mk.injEq] at pair
  by_cases same : a = b
  · omega
  have e : b = t := by omega
  have f : s = a := by omega
  subst b
  subst s
  rcases Nat.lt_or_gt_of_ne same with u|u
  · simp [orientedH04,u,h,show ¬t < a by omega] at eq
  · simp [orientedH04,u,k,show ¬a < t by omega] at eq
end Mine
