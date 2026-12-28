import Kernels.FA4Backward.Main.HandleSafeCensus
import Proofs.Kit.Step
import Proofs.Kit.Launches
import Proofs.Exist.Launches

/-! # The two numerical paths to the tensor handle

Rank zero's span determines the low four bytes of its store and
the low byte of its message. Rank one's store follows its nonzero
message wait. Resolve that wait from all possible sources of its
byte, including the initial zero and the reset. In particular this
does not rely on allocator protection or a unique handle writer.
-/

namespace Lachesis.Backward.Main.Handle
open Front Setup Exec Script

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {H : History S} {t : S.Thread}
  {i j k c n : Nat} {e r : H.E} {l : Place} {v : Val}

private theorem lone (S : Launches) (loc : l ∈ sharedBytes c 288 4 ∨ l = Alloc.hand c) :
    (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone l := by
  rcases loc with mem|rfl
  · obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp mem
    unfold FA4Causal.sm; infer_instance
  unfold Alloc.hand; infer_instance

private theorem width (D : Setup S) (loc : l ∈ sharedBytes c 288 4 ∨ l = Alloc.hand c) :
    (H.X.space l).bits = 8 := by
  rw [H.graph.space]
  rcases loc with mem|rfl
  · obtain ⟨j,_,rfl⟩ := mem_sharedBytes.mp mem
    simp [Launches.prog,D.ls,FA4Causal.sm_eq,Vars.spaceOf,Space.bits]
  simp [Launches.prog,D.ls,Alloc.hand,Vars.spaceOf,Space.bits]

private theorem word_fp {op : Op Empty .thread}
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨sharedBytes c 288 4,op⟩)) :
    H.X.fp e = sharedBytes c 288 4 := by
  simp only [fp_own he,Ev.fp,sharedBytes,List.map_map]
  refine List.map_congr_left fun j hj => ?_
  exact (lone S (.inl (mem_sharedBytes.mpr ⟨j,List.mem_range.mp hj,rfl⟩))).byte

private theorem hand_fp {op : Op Empty .thread}
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨[Alloc.hand c],op⟩)) :
    H.X.fp e = [Alloc.hand c] := by
  rw [fp_own he]
  rfl

/-- Use the same byte positions even if different writes supply
different bytes. An unbounded model pick need only agree modulo
the size of the store. -/
private theorem reconstruct {ls : List Place} (hr : H.X.Reads r) (fp : H.X.fp r = ls)
    (bits8 : ∀ l ∈ ls, (H.X.space l).bits = 8) (fit : n < 2^(8*ls.length))
    (all : ∀ e l, H.X.rf e l r → ∃ m, H.X.fp e = ls ∧ H.X.wv e = .num m ∧
      m % 2^(8*ls.length) = n) :
    H.X.rv r = .num n := by
  rcases H.ok.wf.rv_wf r hr with ⟨obj,w,l,hw,rv⟩ | ⟨⟨a,rv,bound⟩,parts⟩
  · obtain ⟨_,_,wv,_⟩ := all w l hw
    rw [rv,wv] at obj
    cases obj
  rw [fp,width_sum bits8] at bound
  rw [rv]
  refine congrArg Val.num (num_eq_of_parts bound fit ?_)
  intro j hj
  have hit : ls[j]? = some ls[j] := List.getElem?_eq_getElem hj
  have mem := List.getElem_mem hj
  obtain ⟨w,rf⟩ := H.ok.wf.rf_total r ls[j] hr (by rw [In,fp]; exact mem)
  obtain ⟨m,fw,wv,low⟩ := all w ls[j] rf
  have eq := (parts w ls[j] rf).2 j j (bits m (8*j) 8)
    (by rw [fp]; exact hit) (by rw [fw]; exact hit)
    (by rw [wv,bits8 _ mem,Val.part])
  rw [rv,bits8 _ mem,Val.part,Option.some.injEq] at eq
  rw [eq,← low]
  exact (bits_mod m (8*ls.length) (8*j) 8 (by omega)).symm

private theorem source (ev : Census H) (loc : l ∈ sharedBytes c 288 4 ∨ l = Alloc.hand c)
    (hit : H.X.In e l) (ni : ¬H.X.IsInit e) (hw : H.X.Writes e) :
    (∃ d n, H.X.fp e = [Alloc.hand d] ∧ H.X.wv e = .num n ∧
      (n%2^8 = 0 ∨ n%2^8 = 1)) ∨
    (∃ d n, H.X.fp e = sharedBytes d 288 4 ∧ H.X.wv e = .num n ∧
      (n%2^32 = 0 ∨ ∃ t : S.Thread, ∃ i r v,
        H.X.ev r = .own t (t,i) 2 (.acc ⟨[Alloc.hand d],.read (.strong .relaxed .cluster)
          (.wait (.cmp .ne 8 false 0 false)) v⟩) ∧ n = 32*(v.loaded 1 0-1))) := by
  obtain ⟨t,i,k,y,he,m,rec,hr,alloc,ok⟩ := ev.writes c l e loc hit ni hw
  obtain ⟨u,p,legal,rr⟩ := Alloc.passed (Alloc.grant_clean t m) alloc ok
  obtain ⟨n,j,eq,hy⟩ := H.own he
  have ni' : n = i := congrArg Prod.snd eq.symm
  subst n
  rw [In,fp_own he] at hit
  have inY := (lone S loc).mem.mp hit
  have off : l ≠ (S.prog.env t).meet full m ∧ l ≠ Alloc.word (block t) ∧
      l ∉ Alloc.cells (block t) ∧ l ∉ Alloc.cells (block t+1) := by
    rcases loc with h|rfl
    · obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp h
      simp [Alloc.word,Alloc.mem_cells,FA4Causal.sm,shuffle_slot]
    simp [Alloc.word,Alloc.hand,Alloc.mem_cells,shuffle_slot]
  obtain ⟨meet,word,cells,peer⟩ := off
  by_cases lead : lane t = 0
  · rcases Nat.mod_two_eq_zero_or_one (block t) with even|odd
    · obtain ⟨hb,hb'⟩ := Alloc.permit_bytes legal lead even
      by_cases tail : p.num 1 = 0
      all_goals
        rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
          simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead,even,tail] at hy
      all_goals subst y
      all_goals try (simp [Writes,acc?,he,Op.writes] at hw; done)
      all_goals try (simp [Ev.fp,meet,word,cells,peer] at inY; done)
      all_goals first
        | exact .inl ⟨_,p.num 0+1,hand_fp he,by simp [wv,acc?,he],.inr hb'⟩
        | exact .inr ⟨_,32*p.num 0,word_fp he,by simp [wv,acc?,he],.inl hb⟩
    rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
      simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead,odd] at hy
    all_goals subst y
    all_goals try (simp [Writes,acc?,he,Op.writes] at hw; done)
    all_goals try (simp [Ev.fp,meet] at inY; done)
    all_goals try exact .inl ⟨_,0,hand_fp he,by simp [wv,acc?,he],.inl rfl⟩
    obtain ⟨r,rz⟩ := H.earlier he (n:=2) (j:=0) (m:=i)
      (z:=.acc ⟨[Alloc.hand (block t)],.read (.strong .relaxed .cluster)
        (.wait (.cmp .ne 8 false 0 false)) (u.own 7)⟩) (.inr ⟨rfl,by decide⟩)
      (by rw [ownAt,hr,rr]; simp only [Alloc.grant,lead,odd,↓reduceIte]; rfl)
    exact .inr ⟨_,32*((u.own 7).loaded 1 0 - 1),word_fp he,by simp [wv,acc?,he],
      .inr ⟨_,_,_,_,rz,rfl⟩⟩
  rcases k with _|_|_|k <;> rcases j with _|_|j <;>
    simp [ownAt,hr,rr,Alloc.grant,syncEvs,meetEv,lead] at hy
  all_goals subst y
  all_goals try (simp [Writes,acc?,he,Op.writes] at hw; done)
  simp [Ev.fp,meet] at inY

private theorem noHand {d : Nat} : Alloc.hand c ∉ sharedBytes d 288 4 := by
  simp [mem_sharedBytes,Alloc.hand,FA4Causal.sm]

/-- The pair protocol uses only zero and one on the wire. -/
theorem Census.message (ev : Census H) (D : Setup S)
    (hw : H.X.Writes e) (hl : H.X.In e (Alloc.hand c)) :
    ∃ n, H.X.fp e = [Alloc.hand c] ∧ H.X.wv e = .num n ∧ (n%2^8 = 0 ∨ n%2^8 = 1) := by
  by_cases hi : H.X.IsInit e
  · obtain ⟨l,v,he⟩ := hi
    obtain rfl : Alloc.hand c = l := by simpa [In,fp,he] using hl
    have one : 1 < S.launches.length := by simp [D.ls]
    refine ⟨0,by simp [fp,he],?_,.inl rfl⟩
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word (S:=S) ⟨1,one⟩ (l:=.hand (c-c%2)) nofun
  rcases source ev (c:=c) (.inr rfl) hl hi hw with ⟨d,n,fp,wv,lo⟩ | ⟨d,_,fp,_⟩
  · have eq : Alloc.hand c = Alloc.hand d := by simpa [In,fp] using hl
    exact ⟨n,by rw [eq,fp],wv,lo⟩
  rw [In,fp] at hl
  exact (noHand hl).elim

theorem Census.received (ev : Census H) (D : Setup S)
    (he : H.X.ev r = .own t (t,i) k (.acc ⟨[Alloc.hand c],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩)) : v = .num 1 := by
  have hr : H.X.Reads r := by simp [Exec.Reads,acc?,he,Op.reads]
  have fp := hand_fp he
  obtain ⟨s,rf⟩ := H.ok.wf.rf_total _ (Alloc.hand c) hr (by simp [In,fp])
  obtain ⟨hw,_,hl,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨n,fw,wv,lo⟩ := ev.message D hw hl
  have got : H.X.rv r = .num (n%2^8) := by
    refine reconstruct hr fp ?_ (Nat.mod_lt _ (by decide)) ?_
    · intro l h
      obtain rfl := List.mem_singleton.mp h
      exact width D (c:=c) (.inr rfl)
    intro w l hf
    have hl' := (H.ok.wf.rf_wf _ _ _ hf).2.2.2
    obtain rfl : l = Alloc.hand c := by simpa [In,fp] using hl'
    obtain rfl := H.ok.wf.rf_unique _ _ _ _ hf rf
    exact ⟨n,fw,wv,rfl⟩
  have read : H.X.rv r = v := by simp [rv,acc?,he,Op.rv?]
  rw [read] at got
  rcases lo with h|h
  · rw [h] at got
    rw [got] at he
    have bad := H.ok.blocks_answers he rfl
    cases bad
  exact got.trans (congrArg Val.num h)

theorem Census.handle_write (ev : Census H) (D : Setup S)
    (hw : H.X.Writes e) (hi : ¬H.X.IsInit e)
    (hl : H.X.In e l) (mem : l ∈ sharedBytes c 288 4) :
    ∃ n, H.X.fp e = sharedBytes c 288 4 ∧ H.X.wv e = .num n ∧ n%2^32 = 0 := by
  rcases source ev (.inl mem) hl hi hw with ⟨d,_,fp,_⟩ | ⟨d,n,fp,wv,lo⟩
  · obtain rfl : l = Alloc.hand d := by simpa [In,fp] using hl
    exact (noHand mem).elim
  rw [In,fp] at hl
  obtain rfl := (sharedBytes_overlap mem hl).1
  refine ⟨n,fp,wv,lo.elim id ?_⟩
  rintro ⟨_,_,_,_,he,rfl⟩
  rw [ev.received D he]
  rfl

theorem Census.zero (ev : Census H) (D : Setup S)
    (he : H.X.ev r = .own t (t,i) k (.acc ⟨sharedBytes c 288 4,.read .weak .ret v⟩))
    (published : ∃ e, H.X.Writes e ∧ ¬H.X.IsInit e ∧ H.X.Cause e r ∧
      ∀ l ∈ sharedBytes c 288 4, H.X.In e l) : v = .num 0 := by
  obtain ⟨e,hw,ni,hc,hit⟩ := published
  have hr : H.X.Reads r := by simp [Exec.Reads,acc?,he,Op.reads]
  have read : H.X.rv r = v := by simp [rv,acc?,he,Op.rv?]
  have ne : e ≠ r := by
    rintro rfl
    simp [Writes,acc?,he,Op.writes] at hw
  have fp := word_fp he
  rw [← read]
  refine reconstruct hr fp (fun _ h => width D (.inl h)) (by simp [sharedBytes]) ?_
  intro w l rf
  obtain ⟨wr,_,wl,rl⟩ := H.ok.wf.rf_wf _ _ _ rf
  rw [In,fp] at rl
  have fresh : ¬H.X.IsInit w :=
    fun h => H.ok.no_read_init rf h hw (hit l rl) ni ne hc
  exact ev.handle_write D wr fresh wl rl

end Lachesis.Backward.Main.Handle

#print axioms Lachesis.Backward.Main.Handle.Census.zero
