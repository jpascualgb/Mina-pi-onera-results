import SumPay
namespace Mine
open Graph
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {g f : Graph} {S T : V} {x y z : Nat}
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s

include r
theorem totalCharge (d : edges (diff g f) (S++T) ≤ 2) :
 9 + (diff f g).E S S ≤ q g S T 7 + 2*edges (diff g f) (S++T) := by
 let a:=diff f g
 let w:=cost g f S T
 let p:=paid g f S T
 let u:=unpaid g f S T
 have length : ∀ L : V, L.length = (L.filter (short g S T 7)).length + sm L p + sm L u := by
  intro L
  induction L with
  | nil => rfl
  | cons i l ih =>
   have h:=ih
   change l.length = _ + sm l p + sm l u at h
   simp only [List.length_cons,List.filter_cons,sm,List.map_cons,List.sum_cons] at h ⊢
   by_cases e:short g S T 7 i <;> by_cases k:cost g f S T i=0 <;>
    simp [p,u,paid,unpaid,e,k] at h ⊢ <;> omega
 have balS:=length S
 rw [s.size] at balS
 change 9=q g S T 7+sm S p+sm S u at balS
 have t:=s.transfer r
 have le:=exchange a S (fee g S T) w (fun _ hx _ hy e => s.pairPay r hx hy e)
 have pay : sm S p + sm S (fun x => a.d x S*w x) ≤ sm S w := by
  rw [← smadd]
  apply smle
  intro x hx
  have one:=s.matching r d hx
  change a.d x S ≤ 1 at one
  by_cases e:short g S T 7 x
  · have l:=Nat.mul_le_mul_right (w x) one
    simp [p,paid,e];omega
  have z:a.d x S=0 := by
   apply Classical.byContradiction;intro n
   obtain ⟨y,hy,xy⟩:=a.get (show 0<a.d x S by omega)
   exact e (s.lowEnd r d hx hy xy)
  simp [p,paid,e,z,w];split <;> omega
 have bu:=s.budget (f:=f)
 change sm S w ≤ _ at bu
 change sm S u + a.E S S ≤ sm S (fun i => a.d i S * fee g S T i) at t
 change 9+a.E S S ≤ _
 omega
end Source
theorem threeDeletions {v : Nat} (o : Original g v S T 9)
 (free : Free f (S++T)) (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T)) :
 3 ≤ edges (diff g f) (S++T) := by
 have s : Source g S T 7 := sourceOf (m:=7) o
 have r : Target f S T 7 := ⟨free,low⟩
 apply Classical.byContradiction;intro n
 have c:=s.totalCharge r (by omega)
 have a:=s.bs r
 have b:=s.bt r (by
  intro x hx
  have up:=capDegree (m:=7) o.nd o.size o.free o.low x (by simp [hx])
  have ne : g.e x v = false := Bool.eq_false_iff.mpr (fun e => o.far x hx (g.sym e))
  simpa [d,N,ne] using up)
 rw [(diff f g).flip T S,(diff g f).flip T S] at b
 have l:=twice (diff g f) (S++T)
 rw [joinE] at l
 omega
#print axioms threeDeletions
end Mine
