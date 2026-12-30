import ConsumeD
import SplitD
import Cover

namespace Mine
open Graph

theorem commonHSeven {g : Graph} {x y a : Nat} {U : V} :
    a ∈ g.N y (g.N x U) ↔ (a ∈ U ∧ g.e x a) ∧ g.e y a := by
  simp only [Graph.mem]

theorem injHSeven (p : Nat → Nat) (A B : V) (nd : A.Nodup)
    (inj : ∀ a ∈ A, ∀ b ∈ A, p a = p b → a = b)
    (sub : ∀ a ∈ A, p a ∈ B) : A.length ≤ B.length := by
  have h : A.map p ⊆ B := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact sub a ha
  simpa using (mapNodupH04T4 p A nd inj).length_le_of_subset h

set_option maxHeartbeats 1500000 in
theorem nineInputsHSeven {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (nine : (doublesH03 f S (S++T)).length = 9) :
    let A := doublesH03 f S T
    let K := doublesH03 f S S
    A.Nodup ∧ K.Nodup ∧ (∀ t ∈ A, t ∈ T) ∧
    A.length + K.length = 9 ∧ K.length % 2 = 0 ∧
    A.length ≤ 2*4 ∧ 0 < K.length ∧
    (∀ x ∈ S++T, f.d x S = 2 ↔ (diff f g).d x S = 1) ∧
    (∀ x ∈ S, g.d x (S++T) = 8) ∧
    (∀ x ∈ S, g.d x S = 0 → f.d x S = 0) := by
  intro A K
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  obtain ⟨bound,nb,_⟩ := matchingH06 o free low four
  let M := diff f g
  let B := diff g f
  have mono (x : Nat) (hx : x ∈ S++T) : B.d x S = 0 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨y,hy,e⟩ := B.get (show 0 < B.d x S by omega)
    have z := B.pos hx (B.sym e)
    exact (Nat.ne_of_gt z) (nb y hy)
  have old (x : Nat) (hx : x ∈ S++T) : g.d x S ≤ 1 := by
    rcases List.mem_append.mp hx with a|a
    · exact g.one s.ns (s.mat x a)
    · exact s.ext x a
  have one (x : Nat) (hx : x ∈ S++T) : M.d x S ≤ 1 := by
    have q : M.d x (S++T) ≤ 1 := (bound x hx).1
    rw [M.add] at q
    omega
  have eqn (x : Nat) (hx : x ∈ S++T) : g.d x S + M.d x S = f.d x S := by
    have h := bal g f x S
    rw [mono x hx, Nat.add_zero] at h
    exact h
  have mass (U : V) (sub : U ⊆ S++T) :
      (doublesH03 f S U).length ≤ M.E U S ∧
      ((doublesH03 f S U).length = M.E U S →
       ∀ x ∈ U, f.d x S = 2 ↔ M.d x S = 1) := by
    induction U with
    | nil => simp [doublesH03,E]
    | cons x U ih =>
      have hx := sub (by simp : x ∈ x::U)
      obtain ⟨a,b⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have em : M.E (x::U) S = M.d x S + M.E U S := by simp [E]
      have dm : (doublesH03 f S (x::U)).length =
          (doublesH03 f S U).length + (if f.d x S = 2 then 1 else 0) := by
        by_cases h : f.d x S = 2 <;> simp [doublesH03,h]
      have := old x hx
      have e := eqn x hx
      have i := one x hx
      rw [em,dm]
      refine ⟨by split <;> omega, ?_⟩
      intro h y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · split at h <;> omega
      · exact b (by split at h <;> omega) y hy
  obtain ⟨lb,con⟩ := mass (S++T) (fun _ h => h)
  have ub := M.upper (A:=S) (B:=S++T) (fun x hx =>
    (bound x (List.mem_append.mpr (.inl hx))).1)
  rw [M.flip] at ub
  have sz := o.degree
  have same := con (by omega)
  have part (U : V) (sub : U ⊆ S++T) :
      (doublesH03 f S U).length = M.E U S := by
    induction U with
    | nil => simp [doublesH03,E]
    | cons x U ih =>
      have hx := sub (by simp : x ∈ x::U)
      have recU := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have e := same x hx
      have i := one x hx
      have em : M.E (x::U) S = M.d x S + M.E U S := by simp [E]
      rw [em,← recU]
      by_cases h : f.d x S = 2
      · simp [doublesH03,h,e.mp h,Nat.add_comm]
      · have z : M.d x S = 0 := by omega
        simp [doublesH03,h,z]
  have even : K.length = 2*edges M S :=
    (part S (fun _ h => List.mem_append.mpr (.inl h))).trans (twice M S)
  have sum : A.length + K.length = 9 := by
    simp only [doublesH03,List.filter_append,List.length_append] at nine
    unfold A K doublesH03
    omega
  have cap : M.E T S ≤ B.E T (S++T) := by
    have aux (U : V) (sub : U ⊆ T) : M.E U S ≤ B.E U (S++T) := by
      induction U with
      | nil => simp [E]
      | cons x U ih =>
        have hx := sub (by simp : x ∈ x::U)
        have h := ih (fun _ a => sub (List.mem_cons_of_mem _ a))
        have a := s.low x hx
        have b := s.freg r (List.mem_append.mpr (.inr hx))
        have z : g.d x (S++T) + M.d x (S++T) = f.d x (S++T) + B.d x (S++T) := bal g f x _
        rw [M.add] at z
        simp only [E,List.map_cons,List.sum_cons] at h ⊢
        omega
    exact aux T (fun _ h => h)
  have total := twice B (S++T)
  rw [ea] at total
  have val : edges B (S++T) = 4 := four
  have atot : A.length = M.E T S := part T (fun _ h => List.mem_append.mpr (.inr h))
  refine ⟨(List.nodup_append.mp s.nd).2.1.filter _,s.ns.filter _,
    fun _ h => (List.mem_filter.mp h).1,sum,by omega,by omega,by omega,same,?_,?_⟩
  · intro x hx
    have hw : x ∈ S++T := List.mem_append.mpr (.inl hx)
    have h : M.d x (S++T) = 1 := by
      have zz : M.E S (S++T) = S.length := by rw [M.flip]; omega
      have q (U : V) (sub : U ⊆ S) :
          M.E U (S++T) ≤ U.length ∧
          (M.E U (S++T) = U.length → ∀ y ∈ U, M.d y (S++T) = 1) := by
        induction U with
        | nil => simp [E]
        | cons a U ih =>
          obtain ⟨l,t⟩ := ih (fun _ g0 => sub (List.mem_cons_of_mem _ g0))
          have i : M.d a (S++T) ≤ 1 := (bound a (List.mem_append.mpr (.inl (sub (by simp))))).1
          have j : M.E (a::U) (S++T) = M.d a (S++T) + M.E U (S++T) := by simp [E]
          rw [j,List.length_cons]
          refine ⟨by omega, ?_⟩
          intro w y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · omega
          · exact t (by omega) y hy
      exact (q S (fun _ a => a)).2 zz x hx
    have b := bal g f x (S++T)
    have zero : (diff g f).d x (S++T) = 0 := nb x hx
    change (diff f g).d x (S++T) = 1 at h
    rw [zero,s.freg r hw,h] at b
    omega
  · intro x hx z
    have hw : x ∈ S++T := List.mem_append.mpr (.inl hx)
    have a := eqn x hw
    have b := same x hw
    have i := one x hw
    omega
end Mine
