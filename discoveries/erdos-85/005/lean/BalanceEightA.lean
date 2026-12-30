import ConsumeD
import SplitD
namespace Mine
open Graph

private theorem eqEight (f : Graph) (X Y : V) (p : Bool)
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

theorem balanceEight {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S++T))
    (low : ∀ a ∈ S++T, 9 ≤ f.d a (S++T))
    (four : edges (diff g f) (S++T) = 4)
    (x8 : (doublesH03 f S (S++T)).length = 8) :
    let A := doublesH03 f S (S++T)
    let W := zeros85 f S (S++T)
    (∀ t ∈ T, f.d t A ≤ f.d t W) ∧
    (∀ w ∈ W, ∀ b ∈ A, ∃ c ∈ T, f.e w c ∧ f.e b c) ∧
    (∀ b ∈ A, ∀ c ∈ f.N b T, f.d c W = 1 ∧ f.d c A = 1) := by
  intro A W
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  obtain ⟨bd,nb,_⟩ := matchingH06 o free low four
  obtain ⟨cap,tot,_⟩ := splitH03 o free low (fun x hx => (bd x hx).1) nb
  have wl : W.length = 7 := by unfold W; omega
  have mass (U : V) (sub : U ⊆ S++T) :
      f.E U S + (zeros85 f S U).length = U.length + (doublesH03 f S U).length := by
    induction U with
    | nil => simp [E,zeros85,doublesH03]
    | cons x U ih =>
      have a := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have c := cap x (sub (by simp))
      have choices : f.d x S = 0 ∨ f.d x S = 1 ∨ f.d x S = 2 := by omega
      rcases choices with h|h|h <;> simp [E,zeros85,doublesH03,h] at a ⊢ <;> omega
  have bal8 (t : Nat) (ht : t ∈ T) : f.d t A ≤ f.d t W := by
    have tw : t ∈ S++T := List.mem_append.mpr (.inr ht)
    have z := mass (f.N t (S++T)) (fun _ h => (f.mem.mp h).1)
    have w : zeros85 f S (f.N t (S++T)) = f.N t W := by
      simp only [N,W,zeros85,List.filter_filter,Bool.and_comm]
    have a : doublesH03 f S (f.N t (S++T)) = f.N t A := by
      simp only [N,A,doublesH03,List.filter_filter,Bool.and_comm]
    rw [w,a,f.flip] at z
    have ub : f.E S (f.N t (S++T)) ≤ S.length :=
      f.upper fun i hi => commonCountH05T3 s.nd free tw
        (List.mem_append.mpr (.inl hi)) (fun eq => s.sep hi (eq ▸ ht))
    have reg : (f.N t (S++T)).length = 9 := s.freg r tw
    have sz := o.degree
    unfold d
    omega
  have sat (b : Nat) (hb : b ∈ A) :
      (∀ c ∈ f.N b T, f.d c W = 1) ∧ (∀ w ∈ W, f.d w (f.N b T) = 1) := by
    obtain ⟨bw,b2⟩ := List.mem_filter.mp hb
    have bdeg : f.d b S = 2 := beq_iff_eq.mp b2
    have reg := s.freg r bw
    rw [f.add] at reg
    have seven : (f.N b T).length = 7 := show f.d b T = 7 by omega
    have lo (c : Nat) (hc : c ∈ f.N b T) : 1 ≤ f.d c W := by
      obtain ⟨ct,e⟩ := f.mem.mp hc
      exact Nat.le_trans (f.pos hb (f.sym e)) (bal8 c ct)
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
    obtain ⟨l,u⟩ := eqEight f (f.N b T) W false (by simpa using lo)
    obtain ⟨h,vv⟩ := eqEight f W (f.N b T) true (by simpa using hi)
    simp at l h
    rw [f.flip] at l
    exact ⟨u (by rw [f.flip]; omega),vv (by omega)⟩
  refine ⟨bal8,?_,?_⟩
  · intro w hw b hb
    obtain ⟨c,hc,e⟩ := f.get (show 0 < f.d w (f.N b T) by rw [(sat b hb).2 w hw]; decide)
    exact ⟨c,(f.mem.mp hc).1,e,(f.mem.mp hc).2⟩
  · intro b hb c hc
    have a := (sat b hb).1 c hc
    have l := f.pos hb (f.sym (f.mem.mp hc).2)
    have u := bal8 c (f.mem.mp hc).1
    exact ⟨a,by omega⟩
end Mine
