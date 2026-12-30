import Zeros
namespace Mine
open Graph

def doublesH03 (f : Graph) (S X : V) := X.filter (fun y => f.d y S == 2)

theorem splitH03 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ x ∈ S ++ T, 9 ≤ f.d x (S ++ T))
    (ma : ∀ x ∈ S++T, (diff f g).d x (S++T) ≤ 1)
    (nb : ∀ x ∈ S, (diff g f).d x (S++T) = 0) :
    let X := doublesH03 f S (S++T)
    let W := zeros85 f S (S++T)
    (∀ x ∈ S++T, f.d x S ≤ 2) ∧ X.length = W.length + 1 ∧
      (X.length = 8 ∨ X.length = 9) := by
  intro X W
  have s : Source g S T 7 := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨free,low⟩
  have size := o.size
  rw [List.length_cons] at size
  have ls := o.degree
  have g1 (x : Nat) (hx : x ∈ S++T) : g.d x S ≤ 1 := by
    rcases List.mem_append.mp hx with a|a
    · exact g.one s.ns (s.mat x a)
    · exact s.ext x a
  have cap (x : Nat) (hx : x ∈ S++T) : f.d x S ≤ 2 := by
    have a := g1 x hx
    have b := ma x hx
    rw [(diff f g).add] at b
    have := bal g f x S
    omega
  have mono (x : Nat) (hx : x ∈ S++T) : g.d x S ≤ f.d x S := by
    have z : (diff g f).d x S = 0 := by
      apply Classical.byContradiction
      intro h
      obtain ⟨y,hy,e⟩ := (diff g f).get (show 0 < (diff g f).d x S by omega)
      have pos := (diff g f).pos hx ((diff g f).sym e)
      have := nb y hy
      omega
    have := bal g f x S
    omega
  have sums (U : V) (sub : ∀ x ∈ U, x ∈ S++T) :
      f.E U S + (zeros85 f S U).length = U.length + (doublesH03 f S U).length ∧
      g.E U S + (zeros85 f S U).length ≤ U.length := by
    induction U with
    | nil => simp [E,zeros85,doublesH03]
    | cons x U ih =>
      have hx := sub x (by simp)
      have a := mono x hx
      have b := cap x hx
      have c := g1 x hx
      obtain ⟨p,q⟩ := ih (fun y hy => sub y (by simp [hy]))
      have choices : f.d x S = 0 ∨ f.d x S = 1 ∨ f.d x S = 2 := by omega
      rcases choices with h|h|h <;> simp [E,zeros85,doublesH03,h] at p q ⊢ <;> omega
  obtain ⟨mass,bound⟩ := sums (S++T) (fun _ h => h)
  rw [g.flip] at bound
  rw [f.flip] at mass
  have upper := g.lower (A:=S) (B:=S++T) (r:=8) s.inside
  have reg (U : V) (sub : U ⊆ S) : f.E U (S++T) = 9 * U.length := by
    induction U with
    | nil => simp [E]
    | cons x U ih =>
      have hx : x ∈ S := sub (by simp)
      have d := s.freg r (show x ∈ S++T by simp [hx])
      have a := ih (fun _ h => sub (List.mem_cons.mpr (.inr h)))
      simp [E] at a ⊢
      omega
  rw [reg S (fun _ h => h)] at mass
  have pos : 0 < X.length := by unfold X; omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨hw,hz2⟩ := List.mem_filter.mp hz
  have zd : f.d z S = 2 := by simpa using hz2
  have ge := pack85 s r hw (by omega)
  rw [zd] at ge
  refine ⟨cap,?_⟩
  unfold X W
  omega
end Mine
