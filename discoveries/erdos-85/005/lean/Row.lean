import NineD
import SplitD

namespace Mine

def rowReachH04T3 (g f : Graph) (T : V) (k : Nat) : V :=
  T.filter (fun t => decide (0 < f.d t (g.N k T)))

theorem blocksDisjointH04T3
    {g : Graph} {v : Nat} {S T : V}
    (o : Original g v S T 9)
    {p j : Nat} (hp : p ∈ S) (hj : j ∈ S) (hpj : p ≠ j) :
    ∀ t ∈ g.N p T, t ∉ g.N j T := by
  intro t hpt hjt
  have hpt' := g.mem.mp hpt
  have hjt' := g.mem.mp hjt
  have hv : v ∉ S ++ T := by
    have h := o.nd
    simp only [List.nodup_cons] at h
    exact h.1
  have htv : t ≠ v := by
    intro h
    subst t
    exact hv (List.mem_append.mpr (Or.inr hpt'.1))
  have hpW : p ∈ v :: (S ++ T) :=
    List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hp)))
  have hjW : j ∈ v :: (S ++ T) :=
    List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hj)))
  have htW : t ∈ v :: (S ++ T) :=
    List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hpt'.1)))
  have hvW : v ∈ v :: (S ++ T) := by simp
  have h : v = t :=
    o.free p hpW j hjW hpj v hvW t htW
      (g.sym (o.near p hp)) (g.sym (o.near j hj)) hpt'.2 hjt'.2
  exact htv h.symm

theorem rowAvoidsBlockH04T3
    {g f : Graph} {v : Nat} {S T : V}
    (o : Original g v S T 9)
    (free : Free f (S ++ T))
    {k p : Nat} (hk : k ∈ S) (hp : p ∈ S)
    (hkp : f.e k p)
    (keepK : ∀ b ∈ g.N k T, f.e k b)
    (keepP : ∀ t ∈ g.N p T, f.e p t) :
    ∀ t ∈ rowReachH04T3 g f T k, t ∉ g.N p T := by
  intro t hq hpt
  have hq' : t ∈ T ∧ 0 < f.d t (g.N k T) := by
    simpa [rowReachH04T3] using hq
  obtain ⟨b, hb, htb⟩ := f.get hq'.2
  have hbT : b ∈ T := (g.mem.mp hb).1
  have hkne : k ≠ t := by
    intro h
    subst t
    exact (o.far k hq'.1) (o.near k hk)
  have hpT : p ∉ T := by
    intro h
    exact (o.far p h) (o.near p hp)
  have hkW : k ∈ S ++ T := List.mem_append.mpr (Or.inl hk)
  have htW : t ∈ S ++ T := List.mem_append.mpr (Or.inr hq'.1)
  have hbW : b ∈ S ++ T := List.mem_append.mpr (Or.inr hbT)
  have hpW : p ∈ S ++ T := List.mem_append.mpr (Or.inl hp)
  have hbp : b = p :=
    free k hkW t htW hkne b hbW p hpW
      (keepK b hb) htb hkp (f.sym (keepP t hpt))
  exact hpT (hbp ▸ hbT)

theorem rowDisjointH04T3
    {g f : Graph} {v : Nat} {S T : V}
    (o : Original g v S T 9)
    (free : Free f (S ++ T))
    {k p j : Nat} (hk : k ∈ S) (hp : p ∈ S) (hj : j ∈ S)
    (hpj : p ≠ j)
    (hkp : f.e k p) (hkj : f.e k j)
    (keepK : ∀ b ∈ g.N k T, f.e k b)
    (keepP : ∀ t ∈ g.N p T, f.e p t)
    (keepJ : ∀ t ∈ g.N j T, f.e j t) :
    (∀ t ∈ g.N p T, t ∉ g.N j T) ∧
    (∀ t ∈ rowReachH04T3 g f T k, t ∉ g.N p T) ∧
    (∀ t ∈ rowReachH04T3 g f T k, t ∉ g.N j T) := by
  exact ⟨blocksDisjointH04T3 o hp hj hpj,
    rowAvoidsBlockH04T3 o free hk hp hkp keepK keepP,
    rowAvoidsBlockH04T3 o free hk hj hkj keepK keepJ⟩

open Graph
theorem reachSizeH04 {g f : Graph} {S T : V} {v k : Nat}
    (o : Original g v S T 9) (fr : Free f (S++T))
    (low : ∀ x ∈ S++T, 9 ≤ f.d x (S++T))
    (hk : k ∈ S) (seven : (g.N k T).length = 7)
    (keep : ∀ x ∈ g.N k T, f.e k x)
    (cap : ∀ x ∈ S++T, f.d x S ≤ 2) :
    (rowReachH04T3 g f T k).length +
      (cut3 (doublesH03 f S T) (g.N k T)).length = 56 := by
  have s := sourceOf (m:=7) o
  have r : Target f S T 7 := ⟨fr,low⟩
  let B := g.N k T
  have one (x : Nat) (hx : x ∈ T) : f.d x B ≤ 1 := by
    apply f.one (g.nd s.nt k)
    intro a ha b hb ea eb
    have at' := (g.mem.mp ha).1
    have bt := (g.mem.mp hb).1
    exact fr k (by simp [hk]) x (by simp [hx]) (fun h => s.sep hk (h.symm ▸ hx))
      a (by simp [at']) b (by simp [bt]) (keep a ha) ea (keep b hb) eb
  have reach (U : V) (sub : U ⊆ T) :
      (U.filter (fun t => decide (0 < f.d t B))).length = f.E U B := by
    induction U with
    | nil => simp [E]
    | cons x l ih =>
      have h := one x (sub (by simp))
      have b := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      have cases' : f.d x B = 0 ∨ f.d x B = 1 := by omega
      rcases cases' with e|e <;> simp [E,e] at b ⊢ <;> omega
  have count (U : V) (sub : U ⊆ B) :
      f.E U T + (cut3 (doublesH03 f S T) U).length = 8*U.length := by
    induction U with
    | nil => simp [E,cut3]
    | cons x l ih =>
      have h := sub (show x ∈ x::l by simp)
      have xt := (g.mem.mp h).1
      have hw : x ∈ S++T := by simp [xt]
      have lo := f.pos hk (f.sym (keep x h))
      have hi := cap x hw
      have eq := s.freg r hw
      rw [f.add] at eq
      have b := ih (fun _ hx => sub (List.mem_cons.mpr (.inr hx)))
      have cases' : f.d x S = 1 ∨ f.d x S = 2 := by omega
      rcases cases' with e|e <;> simp [E,cut3,doublesH03,xt,e] at b ⊢ <;> omega
  have e := reach T (fun _ h => h)
  rw [f.flip] at e
  have h := count B (fun _ h => h)
  change B.length = 7 at seven
  change (T.filter (fun t => decide (0 < f.d t B))).length +
      (cut3 (doublesH03 f S T) B).length = 56
  omega
end Mine
