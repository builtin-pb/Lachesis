import Proofs.FA4Clc.Matrix.Records
import Proofs.FA4.Matrix.Links
import Proofs.Kit.Barriers.Visits.Fault
import Proofs.Kit.Warp.Order

/-!
# The warp release of the last P store

Equal meeting numbers give equal instruction sites. Every visit to
one of the three warp barriers is mandatory for that key in each
lane. Counting meetings then fixes the key as well as the site.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Warp
open FA4 (Point Profile Thread)
open FA4.Matrix (Link)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {b : Block w}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {t u : Thread ℓ}
  {r : StepOut Loc} {i j m a : Nat} {C : Cert} {special : Flow.Line → Bool}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

namespace Trace

variable (T : Trace w f tape)
  (live : ∀ t, ((tape t).st (runs t).length).fault = false)

include T in
private theorem offer {k n : Nat} {l : Loc} {o : Offer} {ins : Offers} (home : t.1 = w.home)
    (ev : ownAt runs t i k n = some (.meet l o ins)) : (f.pos t i).pc = o.site := by
  obtain ⟨r,hit,mem⟩ := Option.bind_eq_some_iff.mp ev
  obtain ⟨_,_,_,_,facts⟩ := stepFacts ((tape t).step hit)
  exact (T.pc home (List.getElem?_eq_some_iff.mp hit).1).trans
    (facts.meet l o ins ⟨k,n,mem⟩).2.2.2.1.symm

include T live

private theorem sync_record (home : t.1 = w.home) (hit : (runs t)[i]? = some r)
    (site : (f.pos t i).pc ∈ [2681,4095,5048]) :
    ∃ s mt, s.pc = (f.pos t i).pc ∧ r = ⟨syncEvs (ℓ.env d t.1 t.2) s 0 true mt,[]⟩ := by
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  have ok := (show (tape t).Live (runs t).length from ⟨le_rfl,live t⟩).earlier lt
  obtain ⟨b,soft,eq⟩ := T.sync home lt site
  rw [eq]
  exact T.mark_record ok.2 hit home (.warpP b soft) eq

variable (hr : (ℓ.prog d).Runs runs)
  (common : Common C tape (fun t => (runs t).length)) (ok : C.covers special d)
  (other : ∀ g z, special (g,z) → z.mask = none)

include hr common ok other

private theorem same (hi : Visit (runs t) i (.meet w.home a m))
    (hj : Visit (runs u) j (.meet w.home a m)) (hs : (f.pos t i).pc ∈ [2681,4095,5048]) :
    f.pos t i = f.pos u j := by
  induction m using Nat.strong_induction_on generalizing t u i j with
  | _ m ih =>
    have no_lt : ∀ {t u : Thread ℓ} {i j : Nat},
        Visit (runs t) i (.meet w.home a m) → Visit (runs u) j (.meet w.home a m) →
        (f.pos t i).pc ∈ [2681,4095,5048] → f.pos t i < f.pos u j → False := by
      intro t u i j hi hj hs hlt
      obtain ⟨ht1,ht2⟩ := hi.location hr
      obtain ⟨hu1,hu2⟩ := hj.location hr
      obtain ⟨b,soft,eq⟩ := T.sync (Fin.ext ht1) hi.length hs
      obtain ⟨j',hj',hp⟩ := (T.mark (t := u) (Fin.ext hu1) (.warpP b (by omega))).1.prior
        hj.length (by rw [← eq]; exact hlt)
      have hjl := lt_trans hj' hj.length
      have hs' : (f.pos u j').pc ∈ [2681,4095,5048] := by rw [hp,← eq]; exact hs
      have hit := List.getElem?_eq_getElem hjl
      obtain ⟨s,mt,_,he⟩ := T.sync_record live (Fin.ext hu1) hit hs'
      have visit' : ∃ l, Visit (runs u) j' l :=
        ⟨_,_,hit,⟨s.pc,0⟩,mt.1,0,0,by rw [he]; rfl⟩
      obtain ⟨l,h'⟩ := visit'
      obtain ⟨n,hn,rfl⟩ := hj.before hr hj' h'
      obtain ⟨i',hi',h''⟩ := hi.prior hr hn
      have hpos := ih n hn h' h'' hs'
      have heq := f.inj hi.length (lt_trans hi' hi.length) (eq.trans (hp.symm.trans hpos))
      omega
    obtain ⟨k,q,o,ins,hown⟩ := hi.at_event
    obtain ⟨k',q',o',ins',hown'⟩ := hj.at_event
    have hsame : (f.pos u j).pc = (f.pos t i).pc := by
      rw [T.offer (Fin.ext (hj.location hr).1) hown',T.offer (Fin.ext (hi.location hr).1) hown,
        (common.same hr ok other hown hown' (Warp.visit hown).length (Warp.visit hown').length).1]
    rcases Point.trichotomy (f.pos t i) (f.pos u j) with hl | he | hg
    · exact (no_lt hi hj hs hl).elim
    · exact he
    · exact (no_lt hj hi (by rw [hsame]; exact hs) hg).elim

theorem publish (whole : ℓ.nthreads % 32 = 0)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (home : t.1 = w.home) (hp : f.reached t b.warpP)
    (hu : u.1 = t.1) (hw : u.2.val/32 = t.2.val/32) : Link f G u b.warpP t b.warpP := by
  obtain ⟨i,hi,pos⟩ := hp
  have site : (f.pos t i).pc ∈ [2681,4095,5048] := by
    rw [pos]
    simp only [Block.warpP,Block.atKey,Block.softPC]
    split_ifs <;> simp
  have hri := List.getElem?_eq_getElem hi
  obtain ⟨s,mt,_,hrec⟩ := T.sync_record live home hri site
  have hpeers : (ℓ.env d t.1 t.2).peers = 32 := peers (d := d) whole t
  have wait : ownAt runs t i 1 0 = some (.acc ⟨[.meet w.home (t.2.val/32) s.meets],
      .read (.strong .acquire .cta) (.wait (.reached 32)) mt.2.2⟩) := by
    simp only [ownAt,hri,Option.bind_some,hrec,syncEvs,hpeers]
    rw [← home]
    rfl
  obtain ⟨q,hq⟩ := he.own_event wait
  have hv := visit_wait hr he.upTo hq
  obtain ⟨z,hz,hrf,x,⟨j,k,sem,v,ev,k₀,o,ins,meet⟩,hco⟩ :=
    joined whole hr.later he.upTo (covered he) ha hq (u := u) (by rw [hu,home]) hw
  have hj := visit meet
  have eq := T.same live hr common ok other hv hj site
  obtain ⟨j',n,r,hj',hrj,hstage⟩ := he.upTo.own_at ev
  obtain rfl : j = j' := (Prod.mk.inj hj').2
  obtain ⟨s',mt',_,hrec'⟩ :=
    T.sync_record live (hu.trans home) hrj (by rw [← eq]; exact site)
  have hk : k = 0 ∧ sem = .strong (.relaxed,.release) .cta := by
    rcases k with _ | _ | k <;> rcases n with _ | _ | n <;> simp [hrec',syncEvs,meetEv] at hstage
    exact ⟨rfl,hstage.2.1.symm⟩
  obtain ⟨rfl,rfl⟩ := hk
  exact ⟨x,q,0,1,⟨j,_,hj.length,eq.symm.trans pos,ev⟩,⟨i,_,hi,pos,hq⟩,
    Warp.ordered hr he.upTo ha ev hq hu hz hrf hco,by simp [Exec.tcgen05,ev],
    by simp [Exec.tcgen05,hq]⟩

end Trace
end Lachesis.FA4Clc.Proof.Matrix
