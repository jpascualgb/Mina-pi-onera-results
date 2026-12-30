import ConsumeD
import SplitD
namespace Mine
open Graph

private theorem eqGoodH08 (f : Graph) (X Y : V) (p : Bool)
    (h : ∀ x ∈ X, if p then f.d x Y ≤ 1 else 1 ≤ f.d x Y) :
    (if p then f.E X Y ≤ X.length else X.length ≤ f.E X Y) ∧
    (f.E X Y = X.length → ∀ x ∈ X, f.d x Y = 1) := by
  induction X with
  | nil => cases p <;> simp [E]
  | cons a X ih =>
    obtain ⟨le,t⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have i := h a (by simp)
    rw [show f.E (a::X) Y = f.d a Y + f.E X Y by simp [E],List.length_cons]
    refine ⟨by cases p <;> simp at le i ⊢ <;> omega, ?_⟩
    intro w x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · cases p <;> simp at le i ⊢ <;> omega
    · exact t (by cases p <;> simp at le i ⊢ <;> omega) x hx

private theorem goodMassH08 (f : Graph) (B W : V)
    (lo : ∀ t ∈ B, 1 ≤ f.d t W) :
    2*B.length ≤ f.E B W + (B.filter (fun t => f.d t W == 1)).length := by
  induction B with
  | nil => simp
  | cons t B ih =>
    have u := ih (fun x hx => lo x (List.mem_cons_of_mem _ hx))
    have v := lo t (by simp)
    rw [show f.E (t::B) W = f.d t W + f.E B W by simp [E]]
    by_cases h : f.d t W = 1 <;> simp [h] at u ⊢ <;> omega

set_option maxHeartbeats 1600000 in
theorem goodBlockH08 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4) :
    let A := doublesH03 f S (S++T)
    let W := zeros85 f S (S++T)
    ∀ b ∈ A,
      let B := f.N b T
      B.length = 7 ∧
             14 ≤ W.length + (B.filter (fun t => f.d t W == 1)).length ∧
      (∀ t ∈ B, f.d t W = 1 →
                f.d t A = 1 ∧ ∀ i ∈ S, ∃ u ∈ S++T, f.e i u ∧ f.e t u) ∧
      ((∃ t ∈ B, f.d t W ≠ 1) → ∀ w ∈ W, f.d w B = 1) := by
  intro A W
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨cap,tot,casesX⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  have wl : W.length ≤ 8 := by unfold W; omega
  have mass (U : V) (sub : U ⊆ S++T) :
      f.E U S + (zeros85 f S U).length = U.length + (doublesH03 f S U).length := by
    induction U with
    | nil => simp [E,zeros85,doublesH03]
    | cons x U ih =>
      have a := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have c := cap x (sub (by simp))
      have choices : f.d x S = 0 ∨ f.d x S = 1 ∨ f.d x S = 2 := by omega
      rcases choices with h|h|h <;> simp [E,zeros85,doublesH03,h] at a ⊢ <;> omega
  have bal8 (t : Nat) (ht : t ∈ T) : f.d t A ≤ f.d t W ∧
      (f.d t A = f.d t W → ∀ i ∈ S, ∃ u ∈ S++T, f.e i u ∧ f.e t u) := by
    have tw : t ∈ S++T := List.mem_append.mpr (.inr ht)
    have z := mass (f.N t (S++T)) (fun _ h => (f.mem.mp h).1)
    have w : zeros85 f S (f.N t (S++T)) = f.N t W := by
      simp only [N,W,zeros85,List.filter_filter,Bool.and_comm]
    have a : doublesH03 f S (f.N t (S++T)) = f.N t A := by
      simp only [N,A,doublesH03,List.filter_filter,Bool.and_comm]
    rw [w,a,f.flip] at z
    have ub (i : Nat) (hi : i ∈ S) : f.d i (f.N t (S++T)) ≤ 1 :=
      commonCountH05T3 s.nd free tw (List.mem_append.mpr (.inl hi)) (fun eq => s.sep hi (eq ▸ ht))
    obtain ⟨le,eq⟩ := eqGoodH08 f S (f.N t (S++T)) true (by simpa using ub)
    simp at le
    have reg : (f.N t (S++T)).length = 9 := s.freg r tw
    have sz := o.degree
    refine ⟨?_,?_⟩
    · unfold d
      omega
    intro same i hi
    have exactSum : f.E S (f.N t (S++T)) = S.length := by
      unfold d at same
      omega
    obtain ⟨u,hu,iu⟩ := f.get (show 0 < f.d i (f.N t (S++T)) by rw [eq exactSum i hi]; decide)
    exact ⟨u,(f.mem.mp hu).1,iu,(f.mem.mp hu).2⟩
  intro b hb B
  obtain ⟨bw,b2⟩ := List.mem_filter.mp hb
  have bdeg : f.d b S = 2 := beq_iff_eq.mp b2
  have reg := s.freg r bw
  rw [f.add] at reg
  have seven : (f.N b T).length = 7 := show f.d b T = 7 by omega
  have lo (c : Nat) (hc : c ∈ f.N b T) : 1 ≤ f.d c W := by
    obtain ⟨ct,e⟩ := f.mem.mp hc
    exact Nat.le_trans (f.pos hb (f.sym e)) (bal8 c ct).1
  have hi (w : Nat) (hw : w ∈ W) : f.d w (f.N b T) ≤ 1 := by
    obtain ⟨ww,w0⟩ := List.mem_filter.mp hw
    have zero : f.d w S = 0 := beq_iff_eq.mp w0
    have ne : b ≠ w := by intro eq; subst w; omega
    apply Nat.le_trans _ (commonCountH05T3 s.nd free bw ww ne)
    apply (f.nd (f.nd s.nt b) w).length_le_of_subset
    intro c hc
    obtain ⟨bc,wc⟩ := f.mem.mp hc
    obtain ⟨ct,e⟩ := f.mem.mp bc
    exact f.mem.mpr ⟨f.mem.mpr ⟨List.mem_append.mpr (.inr ct),e⟩,wc⟩
  obtain ⟨l,u⟩ := eqGoodH08 f (f.N b T) W false (by simpa using lo)
  obtain ⟨h,vv⟩ := eqGoodH08 f W (f.N b T) true (by simpa using hi)
  simp at l h
  have upper : f.E (f.N b T) W ≤ W.length := by rw [f.flip]; exact h
  refine ⟨seven,?_,?_,?_⟩
  · have cnt := goodMassH08 f (f.N b T) W lo
    unfold B
    omega
  · intro t ht good
    have p := f.pos hb (f.sym (f.mem.mp ht).2)
    obtain ⟨bound,reach⟩ := bal8 t (f.mem.mp ht).1
    exact ⟨by omega,reach (by omega)⟩
  · rintro ⟨t,ht,bad⟩
    have ne : f.E (f.N b T) W ≠ (f.N b T).length := fun z => bad (u z t ht)
    exact vv (by rw [f.flip]; omega)
end Mine
