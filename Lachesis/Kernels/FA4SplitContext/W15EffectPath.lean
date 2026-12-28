import Kernels.FA4SplitContext.W15Effects

/-! # Effects after setup, through both possible retirements -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {j n b i pc : Nat} {x : Entry Location}

namespace Effects

theorem data {y : Buffer} (which : y = Buffer.cuQ ∨ y = .counts)
    (fit : 4*b + 4 ≤ c.bytes y) :
    Effects c p t (read pc (Tile.words c p.ℓ y b) n) := by
  rintro _ _ _ rfl y h
  simp at h
  subst y
  exact .input which fit

theorem fetches {r}
    (hx : x ∈ Tile.loads (S.prog.env t) (words c p.ℓ) r c b) :
    Effects c p t x := by
  unfold Tile.loads at hx
  rcases List.mem_append.mp hx with h|h
  · unfold fetch at h
    split at h <;> simp at h
    subst x
    exact data (.inl rfl) (by change _ ≤ 4*(c.batch+1); omega)
  rcases List.mem_cons.mp h with rfl|h
  · exact warp
  unfold requestCount at h
  split at h <;> simp at h
  subst x
  exact data (.inr rfl) (by change _ ≤ 4*c.batch; omega)

theorem rounds {step v} (hx : x ∈ Tile.rounds (S.prog.env t) pc step v) :
    Effects c p t x := by
  simp only [Tile.rounds,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact warp


theorem wait {odd} (empty : Bool) :
    Effects c p t (Tile.observe pc (Tile.shared t.2.1.val (offset empty) 8) odd) := by
  rintro _ _ ⟨_,_,rfl⟩ _ y h
  simp at h
  rcases h with rfl|rfl <;> exact .wait empty

theorem arrive (empty : Bool) :
    Effects c p t (Tile.release pc (Tile.shared t.2.1.val (offset empty) 8)) := by
  rintro _ _ ⟨_,rfl⟩ _ y h
  simp at h
  subst y
  exact .arrive empty

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem initial
    (hx : x ∈ initScan (S.prog.env t) c (words c p.ℓ) (Tile.params t)) : Effects c p t x := by
  simp only [initScan,List.mem_cons,List.mem_append] at hx
  rcases hx with rfl|h|rfl|h
  · exact par H ht (by decide)
  · exact fetches h
  · exact par H ht (by decide)
  exact rounds h

theorem choices
    (hx : x ∈ Tile.choices (S.prog.env t) c (Tile.params t) b) : Effects c p t x := by
  simp only [Tile.choices,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|h|rfl|rfl|rfl <;> first | exact par H ht (by decide) | exact warp | skip
  unfold Tile.prior at h
  split at h <;> simp at h
  subst x
  exact warp


theorem finish
    (hx : x ∈ Tile.finishScan (S.prog.env t) c (words c p.ℓ) (Tile.params t) b j) :
    Effects c p t x := by
  simp only [Tile.finishScan,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|h|h|rfl
  · exact warp
  · exact fetches h
  · exact rounds h
  exact par H ht (by decide)

theorem idle (hx : x ∈ Tile.resting c p t) : Effects c p t x := by
  simp only [Tile.resting,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|rfl|rfl
  · exact opening h
  · exact initial H ht h
  · exact wait true
  exact leave

theorem live (hx : x ∈ Tile.working c p f t b j) : Effects c p t x := by
  simp only [Tile.working,Tile.visits,Tile.responses,Tile.send,Tile.back,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|((h|h|h|h)|h) <;> try first
    | exact opening h
    | exact initial H ht h
    | exact choices H ht h
    | exact finish H ht h
  · split at h <;> simp at h
    subst x
    rintro _ _ _ rfl y hit
    simp at hit
    subst y
    exact .inc

  rcases h with rfl|rfl|h|rfl|rfl|rfl|rfl|rfl
  · exact wait true
  · exact warp
  · split at h <;> simp at h
    rcases h with rfl|rfl
    · rintro _ _ rfl _ y mem
      simp at mem
      rcases mem with rfl|rfl|rfl|rfl <;> exact .store (by decide) (by decide)
    exact arrive false
  · exact wait false
  · rintro _ _ _ rfl y hit
    simp at hit
    subst y
    exact .receive
  · exact arrive true
  · exact wait true
  exact leave

end Effects
variable {H : History c S p f a}

theorem Exact.effect {es : List (Entry Location)} {z : State} {P : Combine.Path H t es z n}
    (good : Exact P) (pres : H.Present t) (valid : ∀ x ∈ es, Effects c p t x)
    {r : Record} (hr : (H.runs t)[i]? = some r)
    {y : Ev Location} (mem : y ∈ r.own.flatten) : ∃ x, Marks P i x ∧ Effect c p t x y ∧ (∃ m, x.shape m r) := by
  have pre : P.pre[i]? = some r := by
    simpa only [P.steps_eq,good.checked.clear pres,List.append_nil] using hr
  obtain ⟨u,x,hx,rfl⟩ := P.along.cover pre (by rintro rfl; simp at mem)
  obtain ⟨_,hx',_,shape,reply⟩ := action P hx
  cases Option.some.inj (hx'.symm.trans hr)
  have member : x ∈ es := by rw [P.script_eq]; exact List.mem_append_left _ (List.mem_of_getElem? hx)
  refine ⟨x,⟨u,?_,.inl ⟨(List.getElem?_eq_some_iff.mp hx).1,rfl⟩⟩,valid x member shape reply y mem,_,shape⟩
  rw [P.script_eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx


theorem observe (F : Frame H) (D : Domains H) (G : Setup H)
    (ht : t.1.val=1) (warp : t.2.2.val/32=15) (pres : H.Present t)
    {w : H.E} (who : H.X.thOf w = some t) :
    ∃ i k y, H.X.ev w = .own t (t,i) k y ∧ ∃ x, Effect c p t x y := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | unit =>
    obtain ⟨u,i,r,y,hr,hu,issue⟩ := H.issuer ev
    have htu : u=t := by simpa [thOf,ev,issue] using who
    subst u
    exact (hu (no_unit F D G ht warp pres hr)).elim
  | own u q k y =>
    have htu : u=t := by simpa [thOf,ev] using who
    subst u
    obtain ⟨i,j,rfl,h⟩ := H.own ev
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp h
    have mem : y ∈ r.own.flatten :=
      List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
    refine ⟨i,k,y,rfl,?_⟩
    obtain ⟨_,iss⟩ := H.issued.1 t
    rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle

    · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
      obtain ⟨j,hj,answer⟩ := ticket F D G live
      obtain ⟨P⟩ := segment (Tile.issued_live H ht warp hb lo hi hj) iss
      have ok : Exact P := finished F D G ht warp P hb lo hi hj answer
      obtain ⟨x,_,eff,_⟩ := ok.effect pres (fun _ => Effects.live H ht) hr mem
      exact ⟨x,eff⟩
    obtain ⟨P⟩ := segment (Tile.issued_idle H ht warp idle) iss
    have ok : Exact P := resting F D ht warp P idle
    obtain ⟨x,_,eff,_⟩ := ok.effect pres (fun _ => Effects.idle H ht) hr mem
    exact ⟨x,eff⟩

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.observe
