import FilterH02

namespace Mine

-- d, m y b son los grados en G, A y B. e indica pertenencia a S.
theorem doubleH03 (S T : V) (d m b : Nat → Nat)
    (base : ∀ x e : Nat, ((x ∈ S ∧ e = 1) ∨ (x ∈ T ∧ e = 0)) →
      m x ≤ 2 ∧ d x + m x = 9 + e + b x ∧
      (d x = 9 ∨ (d x = 10 ∧ m x = 0)))
    -- a, c, i cuentan las dobles yz, mixtas e internas en Z.
    -- l cuenta los enlaces entre Y y Z, y k el aporte de v.
    (marks : ∀ x e : Nat, ((x ∈ S ∧ e = 1) ∨ (x ∈ T ∧ e = 0)) →
      m x = 2 →
      ∃ s q l a c i k : Nat,
        s ≤ 2 ∧ 18 + b x ≤ 12 + s + 2 * b x + k + q ∧
        k ≤ 2 * e ∧ l + e * s ≤ 2 ∧
        q = a + c + i ∧ a ≤ 1 ∧ (a = 0 ∨ c = 0) ∧
        c + 2 * i ≤ l ∧
        (e = 1 → s = 2 → a = 1 → k = 0) ∧
        (s = 2 → 0 < a + c → ∃ p ∈ S, 0 < b p)) :
    (∀ x ∈ S, m x ≤ 1) ∧ (∀ x ∈ S, b x = 0) ∧
    (∀ x ∈ T, m x ≤ 1) := by
  have hs : ∀ x ∈ S, m x ≤ 1 := by
    intro x hx
    obtain ⟨hm, he, hd⟩ := base x 1 (.inl ⟨hx, rfl⟩)
    have hn : m x ≠ 2 := by
      intro h
      have hr : b x = 1 := by omega
      obtain ⟨s, q, l, a, c, i, k, hS, hM, hk, hl, hq, ha, hac,
        hi, hv, _⟩ := marks x 1 (.inl ⟨hx, rfl⟩) h
      have ha1 : a = 1 := by omega
      have hc0 : c = 0 := by omega
      have hs2 : s = 2 := by omega
      have hk0 := hv rfl hs2 ha1
      omega
    omega
  -- El balance excluye ahora toda baja incidente en S.
  have hb : ∀ x ∈ S, b x = 0 := by
    intro x hx
    obtain ⟨_, he, hd⟩ := base x 1 (.inl ⟨hx, rfl⟩)
    have hm := hs x hx
    omega
  refine ⟨hs, hb, ?_⟩
  intro x hx
  obtain ⟨hm, he, hd⟩ := base x 0 (.inr ⟨hx, rfl⟩)
  have hn : m x ≠ 2 := by
    intro h
    have hr : b x = 2 := by omega
    obtain ⟨s, q, l, a, c, i, k, hS, hM, hk, hl, hq, ha, hac,
      hi, _, hit⟩ := marks x 0 (.inr ⟨hx, rfl⟩) h
    have hq2 : q ≤ 2 := by
      rcases hac with h0 | h0 <;> omega
    have hs2 : s = 2 := by omega
    have hno : ¬ 0 < a + c := by
      intro hpos
      obtain ⟨p, hp, hbp⟩ := hit hs2 hpos
      have hz := hb p hp
      omega
    omega
  omega

end Mine
