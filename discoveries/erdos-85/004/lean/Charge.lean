import Edit
namespace Mine
open Graph
variable {g f : Graph} {S T : V} {m : Nat}
structure Target (f : Graph) (S T : V) (m : Nat) : Prop where
 free : Free f (S++T)
 low : ∀ x ∈ S++T, m+2 ≤ f.d x (S++T)

def marked (g f : Graph) (T : V) (x : Nat) := decide (0 < (diff g f).d x T)
namespace Source
variable (s : Source g S T m) (r : Target f S T m)
include s r
theorem freg {x : Nat} (hx : x ∈ S++T) : f.d x (S++T)=m+2 := by
 apply regular s.nd _ r.free r.low x hx
 rw [List.length_append,Nat.add_comm S.length]
 exact s.total

theorem clean (C : V) (sub : C ⊆ S) (nd : C.Nodup)
 (zero : ∀ x ∈ C, (diff g f).d x T = 0) :
 (diff f g).E C C ≤ (diff g f).E T T := by
 have keep {x i : Nat} (hx : x ∈ C) (hi : i ∈ T) (e : g.e x i) : f.e x i := by
  apply Classical.byContradiction; intro n
  have p := (diff g f).pos hi (de.mpr ⟨e,n⟩)
  rw [zero x hx] at p; omega
 rw [← arcLen,← arcLen]
 apply countMatch (fun p q => g.e p.1 q.1 ∧ g.e p.2 q.2) _ _ (arcNd _ nd nd)
 · rintro ⟨x,y⟩ h
   obtain ⟨hx,hy,e⟩ := arcMem.mp h
   obtain ⟨xy,ne⟩ := de.mp e
   apply Classical.byContradiction; intro no
   apply s.everyPair (sub hx) (sub hy) (f.ne xy) ne
   intro i hi j hj ij
   obtain ⟨it,xi⟩:=g.mem.mp hi
   obtain ⟨jt,yj⟩:=g.mem.mp hj
   have n : ¬ f.e i j := by
    intro edge
    have sx:=sub hx
    have sy:=sub hy
    have eq:=r.free x (by simp [sx]) j (by simp [jt])
      (by intro eq; subst j; exact s.sep sx jt) y (by simp [sy]) i (by simp [it])
      xy (f.sym (keep hy jt yj)) (keep hx it xi) (f.sym edge)
    exact s.sep sy (eq.symm ▸ it)
   exact no ⟨(i,j),arcMem.mpr ⟨it,jt,de.mpr ⟨ij,n⟩⟩,xi,yj⟩
 · rintro ⟨x,y⟩ h ⟨a,b⟩ k ⟨i,j⟩ w ⟨xi,yj⟩ ⟨ai,bj⟩
   obtain ⟨hx,hy,_⟩:=arcMem.mp h
   obtain ⟨ha,hb,_⟩:=arcMem.mp k
   obtain ⟨it,jt,_⟩:=arcMem.mp w
   apply Prod.ext
   · exact Classical.byContradiction fun n => s.separate (sub hx) (sub ha) n i
       (g.mem.mpr ⟨it,xi⟩) (g.mem.mpr ⟨it,ai⟩)
   · exact Classical.byContradiction fun n => s.separate (sub hy) (sub hb) n j
       (g.mem.mpr ⟨jt,yj⟩) (g.mem.mpr ⟨jt,bj⟩)

theorem charge : (diff f g).E S S ≤ (diff g f).E T T +
  4*(diff g f).E S T + 2*(diff g f).E S S := by
 let p := marked g f T
 let C := S.filter (fun x => !p x)
 let D := S.filter p
 have a := s.clean r C (fun {_} h => (List.mem_filter.mp h).1) (s.ns.filter _) (by
  intro x hx
  have e:=(List.mem_filter.mp hx).2
  simp [p,marked] at e
  omega)
 have aux (A : V) (sub : A ⊆ S) : (diff f g).E (A.filter p) S ≤
   2*(diff g f).E A T + (diff g f).E A S := by
  induction A with
  | nil => simp [E]
  | cons x l ih =>
   have hx:=sub (show x ∈ x::l by simp)
   have b:=ih (fun {_} h => sub (List.mem_cons.mpr (.inr h)))
   have lo:=s.inside x hx
   have reg:=s.freg r (by simp [hx] : x ∈ S++T)
   have w:=bal g f x (S++T)
   rw [reg,(diff f g).add,(diff g f).add] at w
   cases e:p x <;> simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,ite_true,
    E,List.map_cons,List.sum_cons] at b ⊢
   · omega
   · simp [p,marked] at e; omega
 have b : (diff f g).E D S ≤ _ := aux S (fun _ h => h)
 let u:=diff f g
 have part1 : u.E S S=u.E D S+u.E C S := part _ _ _ _
 have part2 : u.E C S=u.E D C+u.E C C := by rw [u.flip,part u S C p]
 have part3 : u.E D S=u.E D D+u.E D C := by rw [u.flip,part u S D p,u.flip C D]
 change u.E C C ≤ _ at a
 change u.E D S ≤ _ at b
 change u.E S S ≤ _
 omega
end Source
end Mine

