import Proofs.Exist.Cluster.Multicast
import Proofs.Kit.Finish
import Proofs.Kit.Realizable.Products

/-!
# Copies and arrays in a cluster

For ordinary writes we recover the address from the placed byte.
For multicast we recover only its offset in a CTA's window. Each
byte sent to a given CTA has its own offset.
-/

namespace Lachesis.Exist.Cluster

open Front Realizable Realizable.Layout

theorem mapped {α β : Type} {xs : List α} {ls : List Loc} {f : α → Option Loc}
    {p : α → β} {P : Loc → Prop}
    (h : xs.mapM f = some ls) (nd : (xs.map p).Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, f x = some z → f y = some z → p x = p y)
    (data : ∀ x ∈ xs, ∀ z, f x = some z → P z) :
    ls.Nodup ∧ ls.length = xs.length ∧ ∀ z ∈ ls, P z := by
  have ⟨len,atIdx⟩ := mapM_getElem? h
  refine ⟨?_,len,?_⟩
  · refine List.nodup_iff_eq_of_getElem_eq.mpr ?_
    intro i j hi hj he
    have ai := (atIdx i).trans (List.getElem?_eq_getElem hi)
    have aj := (atIdx j).trans (List.getElem?_eq_getElem hj)
    obtain ⟨x,hx,h1⟩ := Option.bind_eq_some_iff.mp ai
    obtain ⟨y,hy,h2⟩ := Option.bind_eq_some_iff.mp aj
    rw [he] at h1
    apply nd.eq_of_getElem?_eq (by rw [List.length_map,← len]; exact hi)
    rw [List.getElem?_map,List.getElem?_map,hx,hy,Option.map_some,Option.map_some,
      inj x (List.mem_of_getElem? hx) y (List.mem_of_getElem? hy) _ h1 h2]
  · intro z hz
    obtain ⟨x,hx,hz⟩ := mapM_mem h _ hz
    exact data x hx z hz

variable {ℓ : KLaunch} {d : KDecoded} {c t al k m n : Nat} {w : Win} {ls : List Loc}
    (placed : Frame ℓ d) (valid : c < ℓ.nctas)

include placed valid in
private theorem range (h : (List.range k).mapM (fun j => (ℓ.env d c t).locate w 1 (n + j)) = some ls) :
    ls.Nodup ∧ ls.length = k ∧ ∀ l ∈ ls, Data w l := by
  have e := mapped (P := Data w) (p := id) h (by simpa using (List.nodup_range (n := k)))
    (fun _ _ _ _ _ h1 h2 => Nat.add_left_cancel (placed.injective valid h1 h2)) (fun _ _ _ h => locate h)
  rwa [List.length_range] at e

include placed valid in
theorem Frame.bytes (h : (ℓ.env d c t).bytes w al k n = some ls) :
    ls.Nodup ∧ ls.length = k ∧ ∀ l ∈ ls, Data w l := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  exact range placed valid h

include placed valid in
theorem Frame.elems {fps} (h : (ℓ.env d c t).elems w k m n = some fps) :
    fps.length = m ∧ ∀ fp ∈ fps, fp.Nodup ∧ fp.length = k ∧ ∀ l ∈ fp, Data w l := by
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hs⟩ := h
  refine ⟨(mapM_getElem? hs).1.trans List.length_range,?_⟩
  intro fp hfp
  obtain ⟨i,_,h⟩ := mapM_mem hs fp hfp
  exact range placed valid h

private theorem offset_eq {a b r u : Nat}
    (h : mapaOf n a r = some u) (h' : mapaOf n b r = some u) :
    a % PTX.ctaSharedWindow = b % PTX.ctaSharedWindow := by
  unfold mapaOf at h h'
  split at h
  swap
  · cases h
  split at h'
  swap
  · cases h'
  exact Nat.add_left_cancel (Option.some.inj (h.trans h'.symm))

include placed valid in
theorem Frame.bulk {s dw sw dst src a sz ps ad} {cm : Option Nat} {xs : List (Option Nat × Nat)}
    (hc : (ℓ.env d c t).copies s dw sw dst src ((ℓ.env d c t).tmap a) sz = some ps)
    (dist : cm.isSome → (ps.map fun x => x.2 % PTX.ctaSharedWindow).Nodup)
    (hd : (w, ad) ∈ (ℓ.env d c t).dests dw cm) (hx : xs.Sublist ps)
    (h : (xs.mapM fun p => do (ℓ.env d c t).locate w 1 (← ad p.2)) = some ls) :
    ls.Nodup ∧ ls.length = xs.length ∧ ∀ l ∈ ls, Data w l := by
  cases cm with
  | none =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hd)
    simp only [Option.bind_eq_bind,Option.bind_some] at h
    exact mapped h ((copies placed.elements hc).sublist (hx.map Prod.snd))
      (fun _ _ _ _ _ ha hb => placed.injective valid ha hb) (fun _ _ _ hx => locate hx)
  | some m =>
    obtain ⟨r,_,he⟩ := List.mem_map.mp hd
    obtain ⟨_,rfl⟩ := Prod.mk.inj he
    refine mapped h ((dist rfl).sublist (hx.map (fun x => x.2 % PTX.ctaSharedWindow))) ?_ ?_
    · intro a _ b _ z ha hb
      obtain ⟨i,hi,ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨j,hj,hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain rfl := placed.injective valid ha hb
      obtain ⟨_,_,hi⟩ := Option.bind_eq_some_iff.mp hi
      obtain ⟨_,_,hj⟩ := Option.bind_eq_some_iff.mp hj
      exact offset_eq (n := PTX.vol ℓ.cluster) (r := r) hi hj
    · intro _ _ z hz
      obtain ⟨_,_,hz⟩ := Option.bind_eq_some_iff.mp hz
      exact locate hz

include placed valid in
theorem Frame.matrixCells {k tr i fps} (e : (ℓ.env d c t).matrixCells k tr n i = some fps) :
    fps.length = 4 / k * n ∧ ∀ fp ∈ fps, fp.Nodup ∧ fp.length = k ∧ ∀ l ∈ fp, Data (.sp .shared) l := by
  apply Realizable.matrixCells_info e
  exact fun _ _ h => placed.bytes valid h

end Lachesis.Exist.Cluster
