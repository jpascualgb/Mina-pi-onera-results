import Base

namespace Mine

private theorem cutH {x : Nat} {t : V} (h : x ∈ t) :
    ∃ u w : V, t = u ++ x :: w := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact ⟨[], t, rfl⟩
    · obtain ⟨u, w, rfl⟩ := ih hx
      exact ⟨a :: u, w, rfl⟩

private theorem cardH {l t : V} (hn : l.Nodup)
    (s : ∀ x ∈ l, x ∈ t) : l.length ≤ t.length := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    obtain ⟨u, w, rfl⟩ := cutH (s a (by simp))
    have b : l.length ≤ (u ++ w).length := by
      apply ih (t := u ++ w) hl
      intro x hx
      have ne : x ≠ a := by
        rintro rfl
        exact ha hx
      simpa [ne] using s x (by simp [hx])
    simp only [List.length_cons, List.length_append] at b ⊢
    omega

private theorem joinH {l m : V} (hl : l.Nodup) (hm : m.Nodup)
    (d : ∀ x ∈ l, x ∉ m) : (l ++ m).Nodup := by
  induction l with
  | nil => exact hm
  | cons a l ih =>
    obtain ⟨ha, h⟩ := List.nodup_cons.mp hl
    change (a :: (l ++ m)).Nodup
    apply List.nodup_cons.mpr
    exact ⟨by simp [ha, d a (by simp)],
      ih h (fun x hx => d x (by simp [hx]))⟩

private theorem partH (p : Nat → Bool) {l : V} (h : l.Nodup) :
    (l.filter (fun x => !(p x))).Nodup ∧
    (l.filter (fun x => !(p x))).length +
      (l.filter p).length = l.length := by
  induction l with
  | nil => exact ⟨h, rfl⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
    obtain ⟨hd, he⟩ := ih hl
    cases e : p x with
    | false =>
      simp [e, List.nodup_cons, List.mem_filter, hx, hd] <;> omega
    | true =>
      simp [e, hd] <;> omega

-- Aplicación a [229]. Probar que las cinco listas enumeran sin repetir
-- sus conjuntos, que |T| = 71 y que las cuatro inclusiones se cumplen.
-- Identificar Q con los destinos en T desde T_k, P con T_{k'} y J con T_j.
-- Justificar la disjunción dos a dos de Q, P, J.
-- Para z = z_k y r = r_k probar |Q| + z = 56 y |Q ∩ A| ≤ r.
-- Estas premisas gráficas quedan fuera del lema.

theorem filterH02 (T Q A P J : V) (z r : Nat)
    (_hT : T.Nodup) (hQ : Q.Nodup) (hA : A.Nodup)
    (hP : P.Nodup) (hJ : J.Nodup) (n : T.length = 71)
    (sQ : ∀ x ∈ Q, x ∈ T) (sA : ∀ x ∈ A, x ∈ T)
    (sP : ∀ x ∈ P, x ∈ T) (sJ : ∀ x ∈ J, x ∈ T)
    (d : ∀ x ∈ P, x ∉ J)
    (u : ∀ x ∈ Q, x ∉ P) (w : ∀ x ∈ Q, x ∉ J)
    (q : Q.length + z = 56)
    (b : (Q.filter (fun t => decide (t ∈ A))).length ≤ r) :
    A.length + P.length + J.length ≤ 15 + z +
      (P.filter (fun t => decide (t ∈ A))).length +
      (J.filter (fun t => decide (t ∈ A))).length + r := by
  let L := Q ++ (P ++ J)
  have hL : L.Nodup := joinH hQ (joinH hP hJ d) (by
    intro x hx
    simp [u x hx, w x hx])
  obtain ⟨hd, he⟩ := partH (fun x => decide (x ∈ A)) hL
  have h := joinH hd hA (by
    intro x hx ha
    simpa [ha] using (List.mem_filter.mp hx).2)
  have c := cardH (t := T) h (by
    intro x hx
    rcases List.mem_append.mp hx with h₁ | h₂
    · have hx' := (List.mem_filter.mp h₁).1
      simp only [L, List.mem_append] at hx'
      rcases hx' with e | e | e
      · exact sQ x e
      · exact sP x e
      · exact sJ x e
    · exact sA x h₂)
  simp only [L, List.filter_append, List.length_append] at c he
  omega

end Mine
