import Kernels.GemmFp4.Concord
import Kernels.GemmFp4.Handoff

/-! # Loads of the shared allocation word

A preceding write rules out initial bytes. Even if the model takes
different bytes from different writes, all four bytes are zero. -/
namespace Lachesis.GemmFp4
open Front Static
set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {ℓ : KLaunch} {issued : Thread ℓ → List (StepOut Loc)}
  {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- The ordering needed from barrier 2, up to the first failed line. -/
def Ordered (issued : Thread ℓ → List (StepOut Loc)) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∀ (t : Thread ℓ) i s, Run ((ℓ.prog text.program).env t) ((ℓ.prog text.program).env t).start
    ((issued t).take i) s → (∀ r ∈ (issued t).take i, r.fails = false) →
    (s.pc = 379 ∨ s.pc = 645) →
    ∀ e v, X.ev e = .own t (t,i) 0 (.acc ⟨bytes t.1 hand 4,.read .weak .ret v⟩) →
      ∃ w u j k n, X.ev w = .own u (u,j) k (.acc ⟨bytes t.1 hand 4,.write .weak n⟩) ∧ X.BasePath w e

private theorem value {I : Ids} {G : Exec I E} {fp : List I.Loc} {e : E} {v : Val}
    (ad : G.Admitted) (rd : G.Reads e) (rv : G.rv e = v) (eq : G.fp e = fp)
    (width : ∀ l ∈ fp, (G.space l).bits = 8) (len : fp.length = 4)
    (src : ∀ a l, G.rf a l e → G.fp a = fp ∧ ∃ b, G.wv a = .num b ∧ b % 2^32 = 0) :
    v = .num 0 := by
  have ret := ad.wf.rv_wf e rd
  rw [rv,eq] at ret
  rcases ret with ⟨obj,a,l,rf,h⟩|⟨⟨m,rfl,small⟩,parts⟩
  · obtain ⟨_,_,wv,_⟩ := src a l rf
    rw [h,wv] at obj; cases obj
  rw [width_sum width,len] at small
  change m < 256^4 at small
  have low : m % 256^4 = 0 % 256^4 := by
    apply mod_of_bytes
    intro q lt
    have hit := List.getElem?_eq_getElem (show q < fp.length by rwa [len])
    have mem := List.mem_of_getElem? hit
    obtain ⟨a,rf⟩ := ad.wf.rf_total e _ rd (by rw [Exec.In,eq]; exact mem)
    obtain ⟨fa,b,wv,z⟩ := src _ _ rf
    have same := (parts a _ rf).2 q q (b / 256^q % 256) hit (by rw [fa]; exact hit)
      (by rw [wv,width _ mem,part_eight])
    rw [width _ mem,part_eight] at same
    rw [Option.some.inj same]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl|rfl|rfl|rfl <;> omega
  rw [Nat.mod_eq_of_lt small,Nat.zero_mod] at low
  exact congrArg Val.num low

private theorem read_zero (h : Contract ℓ text.program) {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop)
    (ad : X.Admitted) (writers : Writers issued X) {t u : Thread ℓ} {e w : E} {i j k n : Nat} {v : Val}
    (re : X.ev e = .own t (t,i) 0 (.acc ⟨bytes t.1 hand 4,.read .weak .ret v⟩))
    (we : X.ev w = .own u (u,j) k (.acc ⟨bytes t.1 hand 4,.write .weak n⟩))
    (hb : X.BasePath w e) : v = .num 0 := by
  have fp : X.fp e = bytes t.1 hand 4 := by rw [Exec.fp,re]; rfl
  have rd : X.Reads e := by rw [Exec.Reads,Exec.acc?,re]; rfl
  have rv : X.rv e = v := by simp [Exec.rv,Exec.acc?,re,Op.mapR,Op.rv?]
  have src (a l) (rf : X.rf a l e) :
      X.fp a = bytes t.1 hand 4 ∧ ∃ b, X.wv a = .num b ∧ b % 2^32 = 0 := by
    obtain ⟨wr,_,aw,ar⟩ := ad.wf.rf_wf _ _ _ rf
    rw [Exec.In,fp] at ar
    refine stored_zero h hx ad writers ar wr (fun init => ?_) aw
    exact ad.no_read_init rf init (x := w) (by rw [Exec.Writes,Exec.acc?,we]; rfl)
      (by rw [Exec.In,Exec.fp,we]; exact ar) (by simp [Exec.IsInit,we])
      (ad.base_ne hb) (ad.base_cause hb (Exec.proxy_own we) (Exec.proxy_own re))
  have width : ∀ l ∈ bytes t.1 hand 4, (X.space l).bits = 8 := by
    intro l mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rw [hx.events.space]; rfl
  exact value ad rd rv fp width rfl src

theorem handles (h : Contract ℓ text.program) {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop)
    (ad : X.Admitted) (writers : Writers issued X) (before : Ordered issued X) : Handles ℓ issued stop := by
  intro t rs sub room x n _ le c hit prev at_ site r row v own
  have lt := (List.getElem?_eq_some_iff.mp row).choose
  obtain ⟨tail,eq⟩ := sub
  have seen : ownAt issued t n 0 0 = some (.acc ⟨bytes t.1 hand 4,.read .weak .ret v⟩) := by
    rw [ownAt,← eq,List.getElem?_append_left lt,row,Option.bind_some,own]; rfl
  obtain ⟨e,ev⟩ := hx.done (lt.trans_le room) seen
  have take : (issued t).take n = rs.take n := by rw [← eq,List.take_append_of_le_length le]
  have quiet : ∀ r ∈ (issued t).take n, r.fails = false := by
    rw [take]
    intro a ha
    obtain ⟨m,read⟩ := List.mem_iff_getElem?.mp ha
    have small := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.length_take,Nat.min_eq_left le] at small
    rw [List.getElem?_take_of_lt small] at read
    obtain ⟨r',row',_,ok,_⟩ := prev m small _
      (List.getElem?_eq_getElem (small.trans (List.getElem?_eq_some_iff.mp hit).choose))
    obtain rfl := Option.some.inj (read.symm.trans row')
    exact ok
  obtain ⟨_,_,_,_,_,we,hb⟩ := before t n (x.st n) (take.symm ▸ x.prior le) quiet
    (by rw [show (x.st n).pc = c.spot.pc from at_.1]; exact site) e v ev
  exact read_zero h hx ad writers ev we hb

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.handles
