import Three
namespace Mine
open Graph
set_option maxHeartbeats 1000000
variable {g f : Graph} {S T : V} {x y z : Nat}
namespace Source
variable (s : Source g S T 7) (r : Target f S T 7)
include s
theorem lossSeven (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
 (xy : x ≠ y) (xz : x ≠ z) (ne : y ≠ z) (ny : ¬g.e x y) (nz : ¬g.e x z) :
 loss g T x y + loss g T x z ≤ 7 := by
 have a:=s.floor hx
 by_cases l : g.d x T=7
 · obtain ⟨i,hi,e⟩:=s.hasPartner hx l
   have iy : i≠y := by intro eq;subst i;contradiction
   have iz : i≠z := by intro eq;subst i;contradiction
   have xi:=g.ne e
   have b:=s.shortage hx [x,i,y,z] (by simp [xy,xz,ne,iy,iz,xi])
    (by intro j hj;simp at hj;rcases hj with rfl|rfl|rfl|rfl <;> assumption)
   have c:=s.apart hx hi e
   have h:=s.floor hi
   have u:=s.maxCross hx hx
   have even:=twice g (g.N x T)
   simp only [sm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,c] at b ⊢
   omega
 have b:=s.shortage hx [y,z] (by simp [ne]) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> assumption)
 simp [sm] at b
 omega
include r
theorem matchingThree (d : edges (diff g f) (S++T) ≤ 3) (hx : x ∈ S) :
 (diff f g).d x S ≤ 1 := by
 apply (diff f g).one s.ns
 intro y hy z hz a b
 apply Classical.byContradiction;intro n
 have l:=s.lossSeven hx hy hz ((diff f g).ne a) ((diff f g).ne b) n (de.mp a).2 (de.mp b).2
 have ly:=s.floor hy
 have lz:=s.floor hz
 have bound (i : Nat) (hi : i ∈ S) (e : (diff f g).e x i) :
    g.E (g.N x T) (g.N i T) ≤ 3 := by
   have c:=s.chargePair r hx hi (de.mp e).1
   have w:=smSub (A:=[x,i]) (B:=S) (by simp [(diff f g).ne e])
    (by intro j hj;simp at hj;rcases hj with rfl|rfl <;> assumption) (cost g f S T)
   have bu:=s.budget (f:=f)
   simp [sm] at w bu
   omega
 have u:=bound y hy a
 have v:=bound z hz b
 unfold loss at l
 omega
theorem maxThree (d : edges (diff g f) (S++T) ≤ 3) (hx : x ∈ S) (hy : y ∈ S)
 (e : (diff f g).e x y) : g.E (g.N x T) (g.N y T) ≤ 3 := by
 have c:=s.chargePair r hx hy (de.mp e).1
 have b:=smSub (A:=[x,y]) (B:=S) (by simp [(diff f g).ne e]) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> assumption) (cost g f S T)
 have bu:=s.budget (f:=f)
 simp [sm] at b bu;omega
theorem lowEndThree (d : edges (diff g f) (S++T) ≤ 3) (hx : x ∈ S) (hy : y ∈ S)
 (e : (diff f g).e x y) : short g S T 7 x := by
 apply Classical.byContradiction; intro n
 obtain ⟨big,p⟩:=s.high hx n
 obtain ⟨z,hz,xz⟩:=g.get p
 have ne : z≠y := by intro eq;subst z;exact (de.mp e).2 xz
 have b:=s.shortage hx [z,y] (by simp [ne]) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> assumption)
 have a:=s.apart hx hz xz
 have ly:=s.floor hy
 have lz:=s.floor hz
 have u:=s.maxThree r d hx hy e
 simp [sm,loss,a] at b;omega
theorem totalChargeThree (d : edges (diff g f) (S++T) ≤ 3) :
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
  have one:=s.matchingThree r d hx
  change a.d x S ≤ 1 at one
  by_cases e:short g S T 7 x
  · have l:=Nat.mul_le_mul_right (w x) one
    simp [p,paid,e];omega
  have z:a.d x S=0 := by
   apply Classical.byContradiction;intro n
   obtain ⟨y,hy,xy⟩:=a.get (show 0<a.d x S by omega)
   exact e (s.lowEndThree r d hx hy xy)
  simp [p,paid,e,z,w];split <;> omega
 have bu:=s.budget (f:=f)
 change sm S w ≤ _ at bu
 change sm S u + a.E S S ≤ sm S (fun i => a.d i S * fee g S T i) at t
 change 9+a.E S S ≤ _
 omega
end Source
theorem fourIfHigh {v : Nat} (o : Original g v S T 9)
 (free : Free f (S++T)) (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T)) :
 4 ≤ t g S T 7 → 4 ≤ edges (diff g f) (S++T) := by
 have s : Source g S T 7 := sourceOf (m:=7) o
 have r : Target f S T 7 := ⟨free,low⟩
 intro highT
 apply Classical.byContradiction;intro n
 have c:=s.totalChargeThree r (by omega)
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
theorem residualThree {v : Nat} (o : Original g v S T 9)
 (free : Free f (S++T)) (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T)) :
 edges (diff g f) (S++T) = 3 →
 t g S T 7 + 2*(diff g f).E S S + 2*(diff g f).E S T + (diff f g).E T T ≤ 3 := by
 have s : Source g S T 7 := sourceOf (m:=7) o
 have r : Target f S T 7 := ⟨free,low⟩
 intro d3
 have c:=s.totalChargeThree r (by omega)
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
#print axioms Mine.Source.matchingThree
#print axioms Mine.residualThree
end Mine
