import Proofs.FA4.Warp.Peers
import Proofs.FA4.Protocol.Emission
import Proofs.FA4.Grant

/-! # The allocation cannot wait for room

When the performing lane is waiting on the allocator, the done execution
contains only the initial state at that location. The same lane performs
every later update and the allocation holds those updates.
-/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Warp Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {a // D a}}

def Grants (d : KDecoded) (f : Profile ℓ runs) : Prop :=
  ∀ {t i r}, (runs t)[i]? = some r → (f.pos t i).pc = 556 →
    t.2.val/32 = 12 ∧ f.pos t i = ⟨0,0,556⟩ ∧ ∃ s, s.pc = 556 ∧ Grant (ℓ.env d t.1 t.2) s t.1 r

def AllocatorWrites (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∀ {a c}, G.Writes a → ¬G.IsInit a → G.In a (.alloc c) →
    ∃ t : Thread ℓ, ∃ i k x, G.ev a = .own t (t,i) k x ∧ t.1.val = c ∧ t.2.val = 384 ∧ G.Reads a ∧
      (Point.mk 0 0 556 < f.pos t i ∨ f.pos t i = ⟨0,0,556⟩ ∧ k = 2)

namespace ProgressPoints

variable {t : Thread ℓ} {i : Nat} {b : E}

theorem lead_lane (hw : ℓ.nthreads % 32 = 0) (ht : t.2.val/32 = 12) :
    (ℓ.env d t.1 t.2).leads = true ↔ t.2.val = 384 := by
  have hf : (List.finRange 32).find? (fun k => (ℓ.env d t.1 t.2).lanes.testBit k.val) = some 0 := by
    rw [KLaunch.env_lanes]
    rw [List.filter_eq_self.2 (by
      intro k hk
      apply decide_eq_true
      have := List.mem_range.mp hk
      have := t.2.isLt
      omega)]
    decide
  rw [Env.leads,hf]
  simp [Env.lane,KLaunch.env,threadEnv,Fin.ext_iff]
  omega

theorem performs (hw : ℓ.nthreads % 32 = 0) (ht : t.2.val = 384) :
    (ℓ.env d t.1 t.2).leads = true :=
  (lead_lane hw (by rw [ht])).2 ht

theorem room (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D)
    (hgr : Grants d f) (hw : AllocatorWrites f G)
    (hp : G.RestrictsTo D H) (ha : H.Admitted)
    {z v} (hb : G.ev b = .own t (t,i) 2
      (.acc ⟨[.alloc t.1],.rmw .weak (.alloc z 16) (some (.wait (.room 16))) v⟩))
    (hpos : f.pos t i = ⟨0,0,556⟩) (ht : t.2.val = 384) (hwait : G.WaitsAt D b) :
    G.AnswersLast H b := by
  classical
  let l := Loc.alloc t.1
  obtain ⟨w,he⟩ := hx.initial l
  let w0 : {e // D e} := ⟨w,hh.1 _ ⟨_,_,he⟩⟩
  have he0 : H.ev w0 = .init l (.tmem TmemState.init) := hp.init he
  have hi := hx.upTo.own_lt hb
  have hb' : At f G t ⟨0,0,556⟩ 2 b := ⟨i,_,hi,hpos,hb⟩
  have only : ∀ u, H.Writes u → H.In u l → u = w0 := by
    intro u hu hul
    have hw' := (hp.Writes u).1 hu
    have hin := (hp.In u l).1 hul
    by_cases hinit : G.IsInit u.val
    · obtain ⟨l',_,he'⟩ := hinit
      obtain rfl : l = l' := by simpa [Exec.In,Exec.fp,he'] using hin
      exact Subtype.ext (hx.upTo.init_unique he' he)
    obtain ⟨t',j,k,x,hev,hc',ht',hrd,hp'⟩ := hw hw' hinit hin
    have ht't : t' = t := Prod.ext (Fin.ext hc') (Fin.ext (ht'.trans ht.symm))
    subst t'
    have hj := hx.upTo.own_lt hev
    rcases hp' with hlt | ⟨hj',rfl⟩
    · have he' : At f G t (f.pos t j) k u.val := ⟨j,x,hj,rfl,hev⟩
      exact absurd (hh.2.1 b u.val u.property (.inl
        ⟨.inl hwait.2.1,hb'.po hx.upTo he' hlt,.inr ⟨.inl hw',.inr (.inl fun h => h.2 hrd)⟩⟩))
        hwait.1
    · have he' : At f G t ⟨0,0,556⟩ 2 u.val := ⟨j,x,hj,hj',hev⟩
      have hi' := List.getElem?_eq_getElem hi
      obtain ⟨_,_,s,_,mt,v',z',v1,v2,v3,_,heq⟩ := hgr hi' (by rw [hpos])
      have hlead := performs (d := d) (full_warps hd hc) ht
      obtain rfl : b = u.val := hb'.same_event he' hx.upTo hi' hpos
        (x := .acc ⟨[.alloc t.1],.rmw .weak (.alloc z' 16) (some (.wait (.room 16))) v'⟩)
        (by rw [heq]; simp [syncEvs,grantStages,hlead])
      exact (hwait.1 u.property).elim
  have hmem : ∀ l', G.In b l' → l' = l := by simp [Exec.In,Exec.fp,hb,Ev.fp,l]
  refine ⟨.tmem TmemState.init,rfl,
    ⟨w0,l,by simp [Exec.In,Exec.fp,hb,Ev.fp,l],by simp [Exec.Writes,he0],
      by simp [Exec.In,Exec.fp,he0],fun u hu h => ?_⟩,?_,?_⟩
  · rw [only u hu h]
    exact ha.wf.co_irrefl _
  · intro u l' hl' hu hu' _
    rw [hmem l' hl'] at hu'
    rw [only u hu hu']
    simp [Exec.wv,he0]
  · rw [show G.grant? b = some ((t,(t,i)),16) by simp [Exec.grant?,hb]]
    refine ⟨0,by decide,?_⟩
    intro e hg u m hem hu hum _
    obtain ⟨m',key⟩ := Exec.grant_member (G := G) hg
    obtain ⟨k,fp,s,y,n,o,he'⟩ := Exec.grant_event key
    let r := (runs t)[i]
    have hr : (runs t)[i]? = some r := List.getElem?_eq_getElem hi
    obtain ⟨_,_,s',_,mt,v',z',v1,v2,v3,_,heq⟩ := hgr hr (by rw [hpos])
    have hlead := performs (d := d) (full_warps hd hc) ht
    obtain ⟨name,_,_,hn,_⟩ := hx
    obtain ⟨j,p,hij,_,hp⟩ := Prog.own_name hn he'
    obtain rfl : i = j := congrArg Prod.snd hij
    have mem : Ev.acc ⟨fp,.rmw s (.alloc y n) (some (.wait (.room m'))) o⟩ ∈ r.own.flatten := by
      simp only [ownAt,hr,Option.bind_some,Option.bind_eq_some_iff] at hp
      obtain ⟨xs,hxs,ha⟩ := hp
      exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hxs,List.mem_of_getElem? ha⟩
    rw [heq] at mem
    simp [syncEvs,meetEv,grantStages,hlead] at mem
    have hm : m = l := by
      simp [Exec.In,Exec.fp,he',Ev.fp,mem.1] at hem
      exact hem
    subst m
    rw [only u hu hum]
    exact ⟨TmemState.init,by simp [Exec.wv,he0],(by decide : TmemState.init.fits 0 16)⟩

end ProgressPoints
end Lachesis.FA4
