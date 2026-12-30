import Zeros
import StartB
import Double
namespace Mine

theorem matchingH03 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ x ∈ S ++ T, 9 ≤ f.d x (S ++ T))
    (four : edges (diff g f) (S ++ T) = 4) :
    let d := fun x => g.d x (v::(S++T))
    let m := fun x => (diff f g).d x (S++T)
    let b := fun x => (diff g f).d x (S++T)
    let loc := fun (x e : Nat) => (x ∈ S ∧ e = 1) ∨ (x ∈ T ∧ e = 0)
    (∀ x e : Nat, loc x e → 0 < m x →
      9 + 8*d x + b x ≤ 80 + 1 + (b x + e) + 4) →
    (∀ x e : Nat, loc x e → 0 < m x →
      ∃ s q : Nat, s ≤ m x ∧ q + b x ≤ 4 ∧
        9*m x + 8*d x + b x ≤ 80 + s + m x * (b x + e) + 4 + q) →
    (∀ x e : Nat, loc x e → m x = 2 →
      ∃ s q l a c i k : Nat,
        s ≤ 2 ∧ 18 + b x ≤ 12 + s + 2 * b x + k + q ∧
        k ≤ 2 * e ∧ l + e * s ≤ 2 ∧
        q = a + c + i ∧ a ≤ 1 ∧ (a = 0 ∨ c = 0) ∧ c + 2 * i ≤ l ∧
        (e = 1 → s = 2 → a = 1 → k = 0) ∧
        (s = 2 → 0 < a + c → ∃ p ∈ S, 0 < b p)) →
    (∀ x ∈ S++T, m x ≤ 1 ∧ b x ≤ 1) ∧ (∀ x ∈ S, b x = 0) ∧
      (∀ x ∈ T, d x = 10 → b x = 1 ∧ m x = 0) := by
  intro d m b loc single full two
  have base : ∀ x e : Nat, loc x e →
      m x ≤ 2 ∧ d x + m x = 9 + e + b x ∧
      (d x = 9 ∨ (d x = 10 ∧ m x = 0)) := by
    intro x e h
    have mem : x ∈ S++T := List.mem_append.mpr (h.imp And.left And.left)
    have ind : (if g.e x v then 1 else 0 : Nat) = e := by
      rcases h with ⟨hs,rfl⟩|⟨ht,rfl⟩
      · simp [g.sym (o.near x hs)]
      · simp [show ¬g.e x v from fun h' => o.far x ht (g.sym h')]
    have he : e ≤ 1 := by rw [← ind]; split <;> decide
    obtain ⟨_,cap,bal⟩ := startH03 o free low x mem
    rw [ind] at bal
    have deg : 9 ≤ d x := o.low x (List.mem_cons.mpr (.inr mem))
    change d x ≤ 10 at cap
    change d x + m x = 9 + b x + e at bal
    have cost : b x ≤ 4 := by
      rw [← four]
      exact incidentBudget (diff g f) mem
    by_cases pos : 0 < m x
    · have h1 := single x e h pos
      have dd : d x = 9 := by omega
      refine ⟨?_,by omega,Or.inl dd⟩
      obtain ⟨s,q,hs,hq,hf⟩ := full x e h pos
      have eq : b x + e = m x := by omega
      rw [eq] at hf
      have choices : m x ≤ 2 ∨ m x = 3 ∨ m x = 4 ∨ m x = 5 := by omega
      rcases choices with a|a|a|a
      · exact a
      all_goals rw [a] at hf; omega
    · omega
  obtain ⟨hs,hb,ht⟩ := doubleH03 S T d m b base two
  refine ⟨?_,hb,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with s|t
    · exact ⟨hs x s, by rw [hb x s]; decide⟩
    · obtain ⟨_,bal,hd⟩ := base x 0 (.inr ⟨t,rfl⟩)
      have := ht x t
      omega
  · intro x hx hh
    obtain ⟨_,bal,hd⟩ := base x 0 (.inr ⟨hx,rfl⟩)
    omega
end Mine
