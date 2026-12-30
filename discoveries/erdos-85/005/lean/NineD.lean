import FilterH02
namespace Mine

abbrev cut3 (A B : V) := B.filter (fun t => decide (t ∈ A))

-- B,P,C bloques de i,i',Mi. u=Mw para w aislado fijo.
structure RowH03 (T A B P C Q : V) (u r d : Nat) : Prop where
  nq : Q.Nodup
  np : P.Nodup
  nc : C.Nodup
  sq : ∀ t ∈ Q, t ∈ T
  sp : ∀ t ∈ P, t ∈ T
  sc : ∀ t ∈ C, t ∈ T
  pc : ∀ t ∈ P, t ∉ C
  qp : ∀ t ∈ Q, t ∉ P
  qc : ∀ t ∈ Q, t ∉ C
  p7 : P.length = 7
  c7 : C.length = 7
  size : Q.length + (cut3 A B).length = 56
  reach : 7 + r ≤ 8
  full : 7 + r = 8 → u ∈ B
  -- e parejas, f aislados sin vía, d con vía por i'.
  cost : ∃ e f g : Nat, B.length = 2*e + f + d ∧ d ≤ 1 ∧
    (cut3 A Q).length + f ≤ r ∧
    (cut3 A B).length = d+g ∧ g ≤ (cut3 A Q).length + f

abbrev Live3 (z : Nat) :=
  ∃ e f d r : Nat, 7 = 2*e+f+d ∧ d ≤ z ∧ f ≤ r ∧ r ≤ 1 ∧ (r = 1 → 0 < z)

private theorem mass3 (L : V) (h : ∀ z ∈ L, Live3 z) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨e,f,d,r,g,j,k,b,w⟩ := h z (by simp)
    have t := ih (fun y hy => h y (by simp [hy]))
    simp
    by_cases a : r = 1
    · have := w a
      omega
    · omega

theorem nineH03 (T A K : V)
    (ht : T.Nodup) (ha : A.Nodup) (n : T.length = 71)
    (sa : ∀ t ∈ A, t ∈ T)
    (x : A.length + K.length = 9) (ev : K.length % 2 = 0)
    (low : A.length ≤ 2*4)
    -- p=k', R=T_{j'}. Z enumera los z_i de K fuera de k,j,p.
    (pair : 0 < K.length → ∃ (B C P R Q D E Z : V) (u r s d l p : Nat),
      RowH03 T A B P C Q u r d ∧ RowH03 T A C R B D u s l ∧
      r ≤ s ∧ (∀ t ∈ B, t ∉ C) ∧
      A.Perm (cut3 A B ++ cut3 A C ++ cut3 A P ++ cut3 A R ++ E) ∧
      (p ∈ K → d = 0) ∧
      K.length = 2 + (if p ∈ K then 1 else 0) + Z.length ∧
      Z.sum ≤ (cut3 A R).length + E.length ∧ ∀ z ∈ Z, Live3 z) :
    False := by
  have cap {B P C Q : V} {u r d : Nat} (h : RowH03 T A B P C Q u r d)
      (b : B.length = 7) :
      (r = 0 → d = 1 ∧ (cut3 A B).length = 1) ∧
      (cut3 A B).length ≤ 1+r ∧
      A.length ≤ 1 + (cut3 A B).length + (cut3 A P).length +
        (cut3 A C).length + r := by
    obtain ⟨e,f,g,mat,one,cf,zb,rg⟩ := h.cost
    have c : (cut3 A Q).length ≤ r := by omega
    have a := Mine.filterH02 T Q A P C (cut3 A B).length r ht h.nq ha h.np h.nc n
      h.sq sa h.sp h.sc h.pc h.qp h.qc h.size c
    have hp := h.p7
    have hc := h.c7
    simp only [cut3] at cf zb rg a ⊢
    refine ⟨fun h0 => ⟨?_,?_⟩, ?_, ?_⟩ <;> omega
  obtain ⟨B,C,P,R,Q,D,E,Z,u,r,s,d,l,p,k,j,ord,bc,part,pk,sz,fit,al⟩ := pair (by omega)
  have ws := j.reach
  have rk : r = 0 := by
    have : r ≠ 1 := fun e => bc u (k.full (by omega)) (j.full (by omega))
    omega
  obtain ⟨dk,_,fk⟩ := cap k j.c7
  obtain ⟨hd,zk⟩ := dk rk
  have pn : p ∉ K := by
    intro h
    have := pk h
    omega
  rw [ite_eq_right pn] at sz
  have count := part.length_eq
  simp only [List.length_append] at count
  have hz := mass3 Z al
  have two : K.length = 2 := by omega
  have a7 : A.length = 7 := by omega
  -- R queda fuera del trío de k.
  have zj' : (cut3 A R).length ≤ 1 := by omega
  clear fk
  obtain ⟨_,zj,fj⟩ := cap j k.c7
  omega
end Mine
