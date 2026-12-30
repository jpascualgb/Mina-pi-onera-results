import Edge
import SplitD
namespace Mine

private theorem oneH04F {f : Graph} {A : V} {x a b : Nat}
    (h : f.d x A ≤ 1) (s : a ∈ A) (t : b ∈ A)
    (p : f.e x a) (q : f.e x b) : a=b := by
  have i := f.mem.mpr ⟨s,p⟩
  have j := f.mem.mpr ⟨t,q⟩
  unfold Graph.d at h
  generalize f.N x A = l at h i j
  cases l with
  | nil => cases i
  | cons y l =>
    cases l with
    | nil => simp at i j; exact i.trans j.symm
    | cons => simp only [List.length_cons] at h; omega

private theorem pickH04F {P : Nat → Nat → Prop} {s : V}
    (ex : ∀ w ∈ s, ∃ u, P w u) : ∃ p : Nat → Nat, ∀ w ∈ s, P w (p w) := by
  induction s with
  | nil => exact ⟨id,by simp⟩
  | cons w s ih =>
    obtain ⟨u,h⟩ := ex w (by simp)
    obtain ⟨p,hp⟩ := ih (fun x hx => ex x (List.mem_cons_of_mem _ hx))
    refine ⟨fun x => if x=w then u else p x, ?_⟩
    intro x hx
    by_cases e : x=w
    · subst x; simpa using h
    · simpa [e] using hp x ((List.mem_cons.mp hx).resolve_left e)

-- Cierre condicional sin compilar. W=zeros85 f S (S++T), R=extremos de bajas.
-- Faltan E, ma, bd, cut, regularidad para loss, L=W∩S impar, bal,
-- saturación para meet y cap, cuenta de 71 y paridad para hit.
theorem emptyH04F {g f : Graph} {v : Nat} {S T A W L R : V}
    (o : Original g v S T 9) (free : Free f (S++T))
    (_low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T))
    (D : edges (diff g f) (S++T) = 4)
    (E : EdgesH03 g f S T)
    (ma : ∀ x ∈ S++T, (diff f g).d x (S++T) ≤ 1)
    (ax : A = doublesH03 f S (S++T)) (x8 : A.length = 8)
    (k0 : doublesH03 f S S = [])
    (ws : W ⊆ S++T) (ls : ∀ w, w ∈ L ↔ w ∈ W ∧ w ∈ S)
    (nd : L.Nodup) (odd : L.length % 2 = 1)
    (bd : R.length ≤ 2 * edges (diff g f) (S++T))
    (loss : ∀ x ∈ S++T, ∀ t ∈ T, (diff f g).e x t → t ∈ R)
    (cut : ∀ z ∈ R, ∃ b ∈ R, (diff g f).e b z)
    (meet : ∀ w ∈ W, ∀ b ∈ A, ∃ c ∈ T, f.e w c ∧ f.e b c)
    (bal : ∀ b ∈ A, f.d b A ≤ f.d b W)
    (cap : ∀ b ∈ A, ∀ c ∈ A, f.e b c → f.d b W ≤ 1)
    (hit : ∀ w ∈ L, ∃ z ∈ A, g.e w z) : False := by
  let M := diff f g
  let B := diff g f
  have si {x} (h : x ∈ S) : x ∈ S++T := List.mem_append.mpr (.inl h)
  have ti {x} (h : x ∈ T) : x ∈ S++T := List.mem_append.mpr (.inr h)
  have ns := (List.nodup_cons.mp o.nd).2
  have na : A.Nodup := by rw [ax]; exact ns.filter _
  have atT : A ⊆ T := by
    intro a ha
    rw [ax] at ha
    obtain ⟨r,p⟩ := List.mem_filter.mp ha
    exact (List.mem_append.mp r).resolve_left fun s => by
      have q : a ∈ doublesH03 f S S := List.mem_filter.mpr ⟨s,p⟩
      simp [k0] at q
  have ai {x} (h : x ∈ A) := ti (atT h)
  have gain {a} (ha : a ∈ A) : ∃ s ∈ S, M.e a s := by
    by_cases h : 0 < M.d a S
    · exact M.get h
    have old {s} (hs : s ∈ S) (p : f.e a s) : a ∈ g.N s T := by
      refine g.mem.mpr ⟨atT ha,g.sym ?_⟩
      by_cases q : g.e a s
      · exact q
      · exact (h (M.pos hs (de.mpr ⟨p,q⟩))).elim
    have d := f.one (x:=a) (A:=S) (List.pairwise_append.mp ns).1
      (fun i hi j hj p q => E.dis i hi j hj a (old hi p) (old hj q))
    rw [ax] at ha
    have eq : f.d a S = 2 := eq_of_beq (List.mem_filter.mp ha).2
    omega
  have ar : A ⊆ R := by
    intro a ha
    obtain ⟨s,hs,m⟩ := gain ha
    exact loss s (si hs) a (atT ha) (M.sym m)
  have ra : R ⊆ A := by
    intro t ht
    by_cases q : t ∈ A
    · exact q
    · have sub : t::A ⊆ R := by
        intro a ha
        rcases List.mem_cons.mp ha with r|r
        · exact r.symm ▸ ht
        · exact ar r
      have le := (List.nodup_cons.mpr ⟨q,na⟩).length_le_of_subset sub
      rw [List.length_cons] at le
      omega
  have ad {x t} (hx : x ∈ S++T) (ht : t ∈ T) (m : M.e x t) :
      x ∈ S ∧ t ∈ A := by
    have a := ra (loss x hx t ht m)
    obtain ⟨s,hs,p⟩ := gain a
    have e := oneH04F (ma t (ti ht)) (si hs) hx p (M.sym m)
    exact ⟨e ▸ hs,a⟩
  have ub {b x y} (hb : b ∈ A) (hx : x ∈ A) (hy : y ∈ A)
      (p : B.e b x) (q : B.e b y) : x=y :=
    E.low b (atT hb) x (atT hx) y (atT hy)
      (de.mp p).1 (de.mp q).1 (de.mp p).2 (de.mp q).2
  have ua {b x y} (hb : b ∈ A) (hx : x ∈ A) (hy : y ∈ A)
      (p : f.e b x) (q : f.e b y) : x=y :=
    oneH04F (Nat.le_trans (bal b hb) (cap b hb x hx p)) hx hy p q
  have old {x} (h : x ∈ S++T) : x ∈ v::(S++T) := List.mem_cons_of_mem _ h
  have force {w z b} (hw : w ∈ W) (hz : z ∈ A) (hb : b ∈ A)
      (gz : g.e w z) (d : B.e b z) (ne : w ≠ b) :
      w ∈ L ∧ ∃ c ∈ A, M.e w c ∧ f.e b c := by
    obtain ⟨c,ht,wc,bc⟩ := meet w hw b hb
    have gc : g.e b c := by
      by_cases p : g.e b c
      · exact p
      · exact (E.sep b (ad (ai hb) ht (de.mpr ⟨bc,p⟩)).1 (atT hb)).elim
    have m : M.e w c := by
      refine de.mpr ⟨wc,fun q => ?_⟩
      have eq := o.free w (old (ws hw)) b (old (ai hb)) ne
        c (old (ti ht)) z (old (ai hz)) q gc gz (de.mp d).1
      subst c
      exact (de.mp d).2 bc
    obtain ⟨s,a⟩ := ad (ws hw) ht m
    exact ⟨(ls w).mpr ⟨hw,s⟩,c,a,m,bc⟩
  have step {w z} (hw : w ∈ L) (hz : z ∈ A) (p : g.e w z) :
      ∃ b ∈ A, ∃ c ∈ A, B.e b z ∧ M.e w c ∧ f.e b c := by
    obtain ⟨b,r,d⟩ := cut z (ar hz)
    have hb := ra r
    obtain ⟨t,s⟩ := (ls w).mp hw
    have ne : w ≠ b := fun e => E.sep b (e ▸ s) (atT hb)
    obtain ⟨c,hc,m,bc⟩ := (force t hz hb p d ne).2
    exact ⟨b,hb,c,hc,d,m,bc⟩
  have ex : ∀ w ∈ L, ∃ u ∈ L, ∃ z ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      B.e b z ∧ f.e w z ∧ f.e w c ∧ f.e b c ∧ f.e b u ∧
      ∀ a ∈ A, f.e w a → a=z ∨ a=c := by
    intro w hw
    obtain ⟨z,hz,gz⟩ := hit w hw
    obtain ⟨b,hb,c,hc,d,m,bc⟩ := step hw hz gz
    obtain ⟨u,hu,bu⟩ := f.get (Nat.lt_of_lt_of_le (f.pos hc bc) (bal b hb))
    have ul : u ∈ L := by
      by_cases q : g.e u b
      · have ne : u ≠ z := fun e => (de.mp d).2 (e ▸ bu)
        exact (force hu hb hz q (B.sym d) ne).1
      · exact (ls u).mpr ⟨hu,(ad (ws hu) (atT hb) (de.mpr ⟨f.sym bu,q⟩)).1⟩
    obtain ⟨t,s⟩ := (ls w).mp hw
    have uni {a} (ha : a ∈ A) (p : M.e w a) : a=c :=
      oneH04F (ma w (ws t)) (ai ha) (ai hc) p m
    refine ⟨u,ul,z,hz,b,hb,c,hc,d,E.keep w s z (ai hz) gz,(de.mp m).1,bc,bu,?_⟩
    intro a ha fa
    by_cases ga : g.e w a
    · obtain ⟨r,hr,y,hy,k,l,j⟩ := step hw ha ga
      have eq := uni hy l
      subst y
      have er := ua hc hr hb (f.sym j) (f.sym bc)
      subst r
      exact .inl (ub hb ha hz k d)
    · exact .inr (uni ha (de.mpr ⟨fa,ga⟩))
  obtain ⟨p,hp⟩ := pickH04F ex
  have inv (w) (hw : w ∈ L) : p w ∈ L ∧ p (p w) = w ∧ p w ≠ w := by
    obtain ⟨hu,z,hz,b,hb,c,hc,d,wz,wc,bc,bu,q⟩ := hp w hw
    obtain ⟨hv,i,_,j,hj,k,hk,e,_,_,jk,jv,r⟩ := hp (p w) hu
    refine ⟨hu,?_,?_⟩
    · have jw : f.e j w := by
        rcases r b hb (f.sym bu) with t|t
        · subst i
          rw [ub hb hj hz (B.sym e) d]
          exact f.sym wz
        · subst k
          rw [ua hb hj hc (f.sym jk) bc]
          exact f.sym wc
      exact oneH04F (cap j hj k hk jk) ((ls _).mp hv).1 ((ls w).mp hw).1 jv jw
    · intro t
      rw [t] at bu
      exact (q b hb (f.sym bu)).elim (B.ne d) (f.ne bc)
  have no4 : ¬SquareH03 f (S++T) := by
    rintro ⟨y,hy,s,hs,u,hu,t,ht,a,b,c,d,e,l⟩
    exact b (free y hy u hu a s hs t ht c (f.sym d) (f.sym l) e)
  exact eightH03 [] L p E no4 (by simp) nd odd
    (fun _ w hw => (inv w hw).1) (fun _ w hw => (inv w hw).2.1)
    (fun _ w hw => (inv w hw).2.2)

end Mine
