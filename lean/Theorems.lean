import Local
import Global
namespace Mine
open Graph
structure Original (g : Graph) (v : Nat) (S T : V) (k : Nat) : Prop where
 nd : (v::(S++T)).Nodup
 size : (v::(S++T)).length=k*k
 degree : S.length=k
 odd : k%2=1
 lower : 5 ≤ k
 near : ∀ a ∈ S, g.e v a
 far : ∀ a ∈ T, ¬g.e v a
 free : Free g (v::(S++T))
 low : ∀ a ∈ (v::(S++T)), k ≤ g.d a (v::(S++T))
variable {g h : Graph} {v k m : Nat} {S T : V}
theorem sourceOf (o : Original g v S T (m+2)) : Source g S T m := by
 have nd := (List.nodup_cons.mp o.nd).2
 have nv := (List.nodup_cons.mp o.nd).1
 have sub (x : Nat) (hx : x ∈ S++T) : x ∈ v::(S++T) := List.mem_cons.mpr (.inr hx)
 have mat (a : Nat) (ha : a ∈ S++T) : ∀ x ∈ S, ∀ y ∈ S, g.e a x → g.e a y → x=y := by
  intro x hx y hy ax ay
  exact o.free v (by simp) a (sub a ha) (by intro eq; subst a; exact nv ha)
      x (sub x (by simp [hx])) y (sub y (by simp [hy])) (o.near x hx) ax (o.near y hy) ay
 have fr : Frame g S T m := by
  refine ⟨nd,o.degree,?_,?_,?_,?_,?_⟩
  · have l:=o.size; rw [List.length_cons,List.length_append] at l; omega
  · have l:=o.odd; omega
  · exact fun x hx y hy ne i hi j hj => o.free x (sub x hx) y (sub y hy) ne i (sub i hi) j (sub j hj)
  · exact fun a ha => g.one (List.nodup_append.mp nd).1 (mat a (by simp [ha]))
  · intro a ha
    have ne : g.e a v = false := Bool.eq_false_iff.mpr (fun e => o.far a ha (g.sym e))
    have l:=o.low a (by simp [ha]); simpa [d,N,List.filter_cons,ne] using l
 refine ⟨fr,?_,fun a ha => mat a (by simp [ha])⟩
 intro a ha
 have l:=o.low a (by simp [ha])
 have e:=g.sym (o.near a ha)
 simp [d,N,e] at l ⊢
 omega

def Completion (g h : Graph) (S T : V) (k : Nat) :=
 Free h (S++T) ∧ (∀ x ∈ S++T, ∀ y ∈ S++T, g.e x y → h.e x y) ∧
 ∀ x ∈ S++T, k ≤ h.d x (S++T)
theorem noLocal (o : Original g v S T k) : ¬ Completion g h S T k := by
 obtain ⟨m,eq⟩ : ∃ m : Nat, k=m+2 := ⟨k-2, by have := o.lower; omega⟩
 subst k
 rintro ⟨a,b,c⟩
 exact (sourceOf o).localProof (h:=h) ⟨a,b,c⟩
#print axioms noLocal
theorem noGlobal (o : Original g v S T k) : ¬ Completion g h S T k := by
 obtain ⟨m,eq⟩ : ∃ m : Nat, k=m+2 := ⟨k-2, by have := o.lower; omega⟩
 subst k
 rintro ⟨a,b,c⟩
 exact (sourceOf o).globalProof (h:=h) ⟨a,b,c⟩
#print axioms noGlobal
end Mine

