import Eight
import Zeros
namespace Mine

theorem edgeInputsH03 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (mb : ∀ x ∈ S++T, (diff g f).d x (S++T) ≤ 1)
    (nb : ∀ x ∈ S, (diff g f).d x (S++T) = 0) :
    EdgesH03 g f S T ∧ ¬SquareH03 f (S++T) := by
  have s := sourceOf (m:=7) o
  refine ⟨⟨fun i hi ht => s.sep hi ht,?_,?_,?_⟩,?_⟩
  · intro i hi j hj t it jt
    obtain ⟨ht,ie⟩ := g.mem.mp it
    have je := (g.mem.mp jt).2
    have vt : v ≠ t := by
      intro h
      subst t
      exact (List.nodup_cons.mp o.nd).1 (by simp [ht])
    exact o.free v (by simp) t (by simp [ht]) vt i (by simp [hi]) j (by simp [hj])
      (o.near i hi) (g.sym ie) (o.near j hj) (g.sym je)
  · intro i hi t ht e
    apply Classical.byContradiction
    intro n
    have pos := (diff g f).pos ht (de.mpr ⟨e,n⟩)
    rw [nb i hi] at pos
    omega
  · intro y hy a ha b hb ea eb na nb'
    have aa : a ∈ (diff g f).N y (S++T) :=
      (diff g f).mem.mpr ⟨by simp [ha],de.mpr ⟨ea,na⟩⟩
    have bb : b ∈ (diff g f).N y (S++T) :=
      (diff g f).mem.mpr ⟨by simp [hb],de.mpr ⟨eb,nb'⟩⟩
    have h := mb y (by simp [hy])
    change ((diff g f).N y (S++T)).length ≤ 1 at h
    generalize (diff g f).N y (S++T) = z at aa bb h
    cases z with
    | nil => simp at aa
    | cons x xs =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst xs
      simp at aa bb
      exact aa.trans bb.symm
  · rintro ⟨y,hy,i,hi,u,hu,t,ht,ne,nt,yi,iu,ut,ty⟩
    exact nt (free y hy u hu ne i hi t ht yi (f.sym iu) (f.sym ty) ut)
end Mine
