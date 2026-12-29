import Theorems
import Pairs
namespace Mine
open Graph
set_option linter.unusedVariables false
def diff (g h : Graph) : Graph where
 e x y := g.e x y && !h.e x y
 irr x := by simp [g.irr]
 sym := by
  intro x y he
  simp at he ⊢
  exact ⟨g.sym he.1,by cases e : h.e y x with
    | false => rfl
    | true => have := h.sym e; simp [he.2] at this⟩
variable {g f : Graph} {S T : V} {m : Nat}
@[simp] theorem de {x y : Nat} : (diff g f).e x y ↔ g.e x y ∧ ¬ f.e x y := by
 change (g.e x y && !f.e x y) = true ↔ _
 simp
theorem countMatch {A B : Type} (R : A → B → Prop) (a : List A) (b : List B)
 (nd : a.Nodup) (total : ∀ i ∈ a, ∃ j ∈ b, R i j)
 (unique : ∀ i ∈ a, ∀ k ∈ a, ∀ j ∈ b, R i j → R k j → i=k) :
 a.length ≤ b.length := by
 classical
 letI : DecidableEq B := Classical.typeDecidableEq B
 induction a generalizing b with
 | nil => simp
 | cons i l ih =>
  obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
  obtain ⟨j,hj,ij⟩ := total i (by simp)
  have t : ∀ k ∈ l, ∃ w ∈ b.erase j, R k w := by
   intro k hk
   obtain ⟨w,hw,kw⟩ := total k (by simp [hk])
   have ne : w ≠ j := by
    intro eq; subst w
    have e := unique i (by simp) k (by simp [hk]) j hj ij kw
    exact ni (e.symm ▸ hk)
   exact ⟨w,(List.mem_erase_of_ne ne).mpr hw,kw⟩
  have r := ih (b.erase j) nl t (fun k hk v hv w hw =>
   unique k (by simp [hk]) v (by simp [hv]) w (List.mem_of_mem_erase hw))
  have p := List.length_pos_of_mem hj
  rw [List.length_erase_of_mem hj] at r
  simp only [List.length_cons]; omega

def arcs (a : Graph) (X Y : V) := X.flatMap fun x => (a.N x Y).map (fun y => (x,y))
theorem arcLen (a : Graph) (X Y : V) : (arcs a X Y).length=a.E X Y := by
 induction X <;> simp_all [arcs,E,d]
theorem arcMem {a : Graph} {X Y : V} {x y : Nat} :
 (x,y) ∈ arcs a X Y ↔ x ∈ X ∧ y ∈ Y ∧ a.e x y := by
 simp [arcs]
theorem arcNd (a : Graph) {X Y : V} (nx : X.Nodup) (ny : Y.Nodup) :
 (arcs a X Y).Nodup := by
 induction X with
 | nil => simp [arcs]
 | cons x l ih =>
  obtain ⟨hx,hl⟩ := List.nodup_cons.mp nx
  change ((a.N x Y).map (fun y => (x,y)) ++ arcs a l Y).Nodup
  refine List.nodup_append.mpr ⟨?_,ih hl,?_⟩
  · have h:=a.nd ny x
    generalize a.N x Y = W at *
    clear ih
    induction W with
    | nil => simp
    | cons i t ht =>
     obtain ⟨n,d⟩:=List.nodup_cons.mp h
     simp [n,ht d]
  · intro p hp q hq eq
    subst q
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
    exact hx (arcMem.mp hq).1

theorem ea (a : Graph) (A B C : V) : a.E (A++B) C=a.E A C+a.E B C := by
 simp [E]
theorem part (a : Graph) (A B : V) (p : Nat → Bool) :
 a.E A B = a.E (A.filter p) B + a.E (A.filter (fun x => !p x)) B := by
 induction A with
 | nil => simp [E]
 | cons x l ih =>
  cases h:p x <;> simp [E,h] at ih ⊢ <;> omega
theorem bal (g f : Graph) (x : Nat) (Y : V) :
 g.d x Y + (diff f g).d x Y = f.d x Y + (diff g f).d x Y := by
 induction Y with
 | nil => simp [d,N]
 | cons y l ih =>
  cases a:g.e x y <;> cases b:f.e x y <;> simp [d,N,a,b,diff] at ih ⊢ <;> omega
end Mine

