import ExactD
namespace Mine
private theorem unpackH05F :
    ∀ L : V, L.length = 2 → ∃ y z, L = [y,z]
  | [], h => by cases h
  | [_], h => by cases h
  | [y,z], _ => ⟨y,z,rfl⟩
  | _::_::_::_, h => by simp only [List.length_cons] at h <;> omega

-- Obligaciones externas de consumo para Q exacta.
-- El total Y-Z incluye las bajas. Una doble mixta consume su propia
-- baja y una interna dos enlaces conservados.
abbrev ConsumeH05F (g f : Graph) (v : Nat) (S T : V) :=
  ∀ x e y z : Nat, ((x ∈ S ∧ e = 1) ∨ (x ∈ T ∧ e = 0)) →
    (diff f g).d x (S++T) = 2 →
    y ∈ S++T → z ∈ S++T → y ≠ z →
    (diff f g).e x y → (diff f g).e x z →
    ∀ Q, exactQH05 g f (S++T) x y z Q →
      let s := g.d v [y,z]
      let q := Q.length
      q ≤ 2 ∧
      (e = 1 → s = 1 → q ≤ 1) ∧
      (e = 1 → s = 2 → 0 < q → (diff g f).e y z) ∧
      (e = 0 → s = 2 → 2 ≤ q →
        ∃ p ∈ S, 0 < (diff g f).d p (S++T))

variable {g f : Graph} {S T : V} {v x e : Nat}
variable (o : Original g v S T 9) (free : Free f (S++T))
  (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
  (four : edges (diff g f) (S++T) = 4)
  (two : ConsumeH05F g f v S T)

include o free low four two

-- Toda doble fuerza e = 0 y una baja incidente en S.
private theorem forcedH05F
    (loc : (x ∈ S ∧ e = 1) ∨ (x ∈ T ∧ e = 0))
    (big : 1 < (diff f g).d x (S++T)) :
    e = 0 ∧ ∃ p ∈ S, 0 < (diff g f).d p (S++T) := by
  obtain ⟨hd,hb,hm⟩ := positiveBaseF o free low four loc (by omega)
  have m : (diff f g).d x (S++T) = 2 := by omega
  have be : (diff g f).d x (S++T) + e = 2 := hb.symm.trans m
  have hx : x ∈ S++T := List.mem_append.mpr (loc.imp And.left And.left)
  have ev : (if g.e x v then 1 else 0) = e := by
    rcases loc with ⟨xs,rfl⟩ | ⟨xt,rfl⟩
    · exact ite_eq_left (g.sym (o.near x xs))
    · exact ite_eq_right (fun h => o.far x xt (g.sym h))
  obtain ⟨y,z,h⟩ := unpackH05F ((diff f g).N x (S++T)) m
  have nd := (diff f g).nd (List.nodup_cons.mp o.nd).2 x
  rw [h] at nd
  have ne : y ≠ z := by simpa using (List.nodup_cons.mp nd).1
  have atY (a : Nat) : a ∈ [y,z] → a ∈ S++T ∧ (diff f g).e x a := by
    rw [← h]
    exact (diff f g).mem.mp
  obtain ⟨hy,xy⟩ := atY y (by simp)
  obtain ⟨hz,xz⟩ := atY z (by simp)
  obtain ⟨Q,hQ⟩ := exactExistsH05 (g:=g) (f:=f) (List.nodup_cons.mp o.nd).2 x y z
  have ineq := pairBoundH05 o free four hx hy hz ne xy xz hQ
  rw [hd,ev,be] at ineq
  obtain ⟨bound,one,ss,tt⟩ := two x e y z loc m hy hz ne xy xz Q hQ
  have shape : g.d v [y,z] ≤ 2 ∧
      (g.d v [y,z] = 2 → g.e v y ∧ g.e v z) := by
    cases u : g.e v y <;> cases w : g.e v z <;>
      simp [Graph.d,Graph.N,u,w]
  have le := shape.1
  rcases loc with ⟨xs,rfl⟩ | ⟨_,rfl⟩
  · have s : g.d v [y,z] = 2 := by
      by_cases h1 : g.d v [y,z] = 1
      · have := one rfl h1
        omega
      · omega
    have near (a : Nat) (ha : a ∈ S++T) (va : g.e v a) : a ∈ S :=
      (List.mem_append.mp ha).resolve_right (fun ht => o.far a ht va)
    obtain ⟨vy,vz⟩ := shape.2 s
    exact (forbidSSSF o free low four xs (near y hy vy) (near z hz vz)
      xy xz (ss rfl s (by omega))).elim
  · exact ⟨rfl,tt rfl (by omega) (by omega)⟩

theorem doubleSH05F (xs : x ∈ S) :
    (diff f g).d x (S++T) ≤ 1 := by
  apply Nat.le_of_not_lt
  intro h
  have := (forcedH05F o free low four two (e := 1) (.inl ⟨xs,rfl⟩) h).1
  omega

theorem noLossSH05F : ∀ a ∈ S, (diff g f).d a (S++T) = 0 := by
  intro a ha
  have hm := doubleSH05F o free low four two ha
  by_cases hp : 0 < (diff f g).d a (S++T)
  · have := (positiveBaseF o free low four (e := 1) (.inl ⟨ha,rfl⟩) hp).2.1
    omega
  · obtain ⟨_,hd,eq⟩ := startH03 o free low a (List.mem_append.mpr (.inl ha))
    rw [ite_eq_left (g.sym (o.near a ha))] at eq
    omega

theorem doubleTH05F (xt : x ∈ T) :
    (diff f g).d x (S++T) ≤ 1 := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨p,hp,hb⟩ :=
    (forcedH05F o free low four two (e := 0) (.inr ⟨xt,rfl⟩) h).2
  have := noLossSH05F o free low four two p hp
  omega

theorem matchingH05F :
    let d := fun a => g.d a (v::(S++T))
    let m := fun a => (diff f g).d a (S++T)
    let b := fun a => (diff g f).d a (S++T)
    (∀ a ∈ S++T, m a ≤ 1 ∧ b a ≤ 1) ∧ (∀ a ∈ S, b a = 0) ∧
      (∀ a ∈ T, d a = 10 → b a = 1 ∧ m a = 0) := by
  have hs := noLossSH05F o free low four two
  have ht (a : Nat) (ha : a ∈ T) :
      ((diff f g).d a (S++T) ≤ 1 ∧ (diff g f).d a (S++T) ≤ 1) ∧
      (g.d a (v::(S++T)) = 10 →
        (diff g f).d a (S++T) = 1 ∧ (diff f g).d a (S++T) = 0) := by
    obtain ⟨_,hd,eq⟩ := startH03 o free low a (List.mem_append.mpr (.inr ha))
    have nv : ¬g.e a v := fun h => o.far a ha (g.sym h)
    rw [ite_eq_right nv] at eq
    have hm := doubleTH05F o free low four two ha
    have h : g.d a (v::(S++T)) = 9 ∨ (diff f g).d a (S++T) = 0 := by
      by_cases hp : 0 < (diff f g).d a (S++T)
      · exact Or.inl (positiveBaseF o free low four (e := 0)
          (.inr ⟨ha,rfl⟩) hp).1
      · exact Or.inr (by omega)
    refine ⟨⟨hm,by omega⟩,?_⟩
    intro h10
    constructor <;> omega
  refine ⟨?_,hs,fun a ha => (ht a ha).2⟩
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · have hb := hs a h
    exact ⟨doubleSH05F o free low four two h,Nat.le_trans (Nat.le_of_eq hb) (Nat.zero_le _)⟩
  · exact (ht a h).1

end Mine

