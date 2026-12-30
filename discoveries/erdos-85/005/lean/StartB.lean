import Parity
namespace Mine

theorem startH03 {g f : Graph} {S T : V} {v : Nat}
    (o : Original g v S T 9) (free : Free f (S ++ T))
    (low : ∀ x ∈ S ++ T, 9 ≤ f.d x (S ++ T)) :
    ∀ x ∈ S ++ T,
      f.d x (S++T) = 9 ∧ g.d x (v::(S++T)) ≤ 10 ∧
      g.d x (v::(S++T)) + (diff f g).d x (S++T) =
        9 + (diff g f).d x (S++T) + (if g.e x v then 1 else 0) := by
  intro x hx
  have reg := regular (m:=7) (List.nodup_cons.mp o.nd).2
    (by simpa only [List.length_cons] using o.size) free low x hx
  refine ⟨reg, capDegree (m:=7) o.nd o.size o.free o.low x
    (List.mem_cons.mpr (.inr hx)), ?_⟩
  have b := bal g f x (S++T)
  have h : g.d x (v::(S++T)) = g.d x (S++T) + (if g.e x v then 1 else 0) := by
    cases t : g.e x v <;> simp [Graph.d,Graph.N,t]
  omega

private theorem mapUnique {l : List (Nat × Nat)} (nd : l.Nodup)
    (inj : ∀ p ∈ l, ∀ q ∈ l, p.2 = q.2 → p=q) :
    (l.map Prod.snd).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨np,nl⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nl (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro h
    obtain ⟨q,hq,e⟩ := List.mem_map.mp h
    exact np ((inj q (by simp [hq]) p (by simp) e) ▸ hq)

theorem noReturnH03 {g : Graph} {W : V} (fr : Free g W)
    (x : Nat) (hx : x ∈ W) (nd : W.Nodup) :
    ((arcs g (g.N x W) (W.erase x)).map Prod.snd).Nodup := by
  apply mapUnique (arcNd g (g.nd nd x) (nd.erase x))
  · intro p hp q hq eq
    obtain ⟨a,t⟩ := p
    obtain ⟨b,u⟩ := q
    change t = u at eq
    subst u
    obtain ⟨ha,ht,at'⟩ := arcMem.mp hp
    obtain ⟨hb,_,bt⟩ := arcMem.mp hq
    obtain ⟨aw,xa⟩ := g.mem.mp ha
    obtain ⟨bw,xb⟩ := g.mem.mp hb
    obtain ⟨ne,tw⟩ := nd.mem_erase_iff.mp ht
    have e := fr x hx t tw (Ne.symm ne) a aw b bw xa (g.sym at') xb (g.sym bt)
    exact Prod.ext e rfl

theorem mixedH03 {g f : Graph} {W : V} (fr : Free f W)
    {x y a t : Nat} (hx : x ∈ W) (hy : y ∈ W) (ha : a ∈ W)
    (ht : t ∈ W) (xt : x ≠ t) (xy : (diff f g).e x y)
    (xa : g.e x a) (surv : f.e x a) (yt : f.e y t) (orig : g.e a t) :
    (diff g f).e a t := by
  obtain ⟨fy,ng⟩ := de.mp xy
  apply de.mpr
  refine ⟨orig, ?_⟩
  intro ft
  have e := fr x hx t ht xt y hy a ha fy (f.sym yt) surv (f.sym ft)
  exact ng (e.symm ▸ xa)
end Mine
