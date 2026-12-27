import Kernels.SparseAttention.NamedBare
import Kernels.SparseAttention.Named
import Kernels.SparseAttention.Sync

/-! # Resolving the named barrier records in the body

Only the eight sites after the startup barrier remain. Two use a
warp-dependent ID and six use a fixed one. A failed meeting produces
no accesses to the barrier word. -/

namespace Lachesis.SparseAttention.Named
open Front Flow Shield

variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {s z : State} {r : Rec} {p : Nat} {b : Bar}

private def locate : Test := fun p _ l _ _ =>
  match l.2 with
  | .bar .. => sites.any (Nat.beq p)
  | _ => true

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem site0 : thousand locate 0 = true := by decide +kernel
private theorem site1 : thousand locate 1000 = true := by decide +kernel
private theorem site2 : thousand locate 2000 = true := by decide +kernel
private theorem site3 : thousand locate 3000 = true := by decide +kernel

private theorem outside (lo : 126 ≤ p) (hi : p < 3212) (no : p ∉ sites) :
    ∀ a c f, (line p).2 ≠ .bar a c f := by
  intro a c f he
  have test := tested site0 site1 site2 site3 lo hi
  simp only [edges,locate,he] at test
  obtain ⟨q,hq,e⟩ := List.any_eq_true.mp test
  exact no ((nbeq.mp e).symm ▸ hq)

private def Form (t : Thread k) (s : State) : Prop :=
  ∃ b : Bar, Member t b ∧ ∃ a c : Nat,
    line s.pc = (none,.bar (.reg a) (.reg c) .sync) ∧
    s.regs a = some b.id.val ∧ s.regs c = some b.count

private theorem form (h : Shield.Bound t s) (cnt : Counts s) (site : s.pc ∈ sites) : Form t s := by
  have low : t.2.val < 128 := by
    have hz := h.zone
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with e|e|e|e|e|e|e|e <;> rw [e] at hz <;>
      change (Nat.ble 0 t.2.val && Nat.blt t.2.val 128 && true) = true at hz <;>
      simpa [Nat.ble_eq,Nat.blt_eq] using hz
  have known {a v : Nat} (test : valAt s.pc 0 true t.2.val 0 a = some v) :
      s.regs a = some v := h.known.valAt (key := 0) (lane := true) test
  have pair {a c : Nat} (lineAt : line s.pc = (none,.bar (.reg a) (.reg c) .sync))
      (id : valAt s.pc 0 true t.2.val 0 a = some (9 + wp t % 2))
      (num : s.regs c = some 64) : Form t s := by
    rcases show wp t % 2 = 0 ∨ wp t % 2 = 1 by omega with e|e <;> rw [e] at id
    · exact ⟨.even,⟨low,e⟩,a,c,lineAt,known id,num⟩
    · exact ⟨.odd,⟨low,e⟩,a,c,lineAt,known id,num⟩
  have all {a c : Nat} (lineAt : line s.pc = (none,.bar (.reg a) (.reg c) .sync))
      (id : valAt s.pc 0 true t.2.val 0 a = some 8)
      (num : s.regs c = some 128) : Form t s :=
    ⟨.all,low,a,c,lineAt,known id,num⟩
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,_,c8⟩ := cnt
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with e|e|e|e|e|e|e|e
  · exact pair (a := 123) (by rw [e]; rfl) (by rw [e]; rfl) (c1 e)
  · exact pair (a := 406) (by rw [e]; rfl) (by rw [e]; rfl) (c2 e)
  · exact all (a := 530) (by rw [e]; rfl) (by rw [e]; rfl) (c3 e)
  · exact all (a := 1493) (by rw [e]; rfl) (by rw [e]; rfl) (c4 e)
  · exact all (a := 1909) (by rw [e]; rfl) (by rw [e]; rfl) (c5 e)
  · exact all (a := 2118) (by rw [e]; rfl) (by rw [e]; rfl) (c6 e)
  · exact all (a := 2324) (by rw [e]; rfl) (by rw [e]; rfl) (c7 e)
  · exact all (a := 2466) (by rw [e]; rfl) (by rw [e]; rfl) (c8 e)

def record (t : Thread k) (m pc : Nat) (b : Bar) (u : Told) : Rec :=
  ⟨Tree.met t m pc b.id.val false u ++ [[arrival t.1 b (u.own 2)],
    [passage t.1 b (u.own 2) (u.own 3)]],[]⟩

theorem resolve (h : Setup k d) (hn : Next (env k d t) s r z)
    (bound : Shield.Bound t s) (cnt : Counts s) :
    Bare r ∨ ∃ b u, Member t b ∧ r = record t s.meets s.pc b u := by
  have lt := (next_goes h hn).1
  by_cases site : s.pc ∈ sites
  swap
  · exact .inl (bare h hn (outside bound.pc lt site))
  obtain ⟨x,mem,a,c,lineAt,id,num⟩ := form bound cnt site
  let op : Instr Reg := .bar (.reg a) (.reg c) .sync
  let e := env k d t
  let rest := fun u : Told => barEvs (Loc.bar t.1 x.id) (x.count,none) 0 x.size 1 true
    (u.own 2) (u.own 3)
  have hs : Flow.At (fun _ => True) s s.pc s.meets [] :=
    ⟨rfl,rfl,(fun _ _ v => by cases v),trivial⟩
  have fetch := hs.fetch (h.ofText t) (l := (none,op)) (Nat.blt_eq.mpr lt) lineAt
  have step (u : Told) (w : Pick) : Instr.step e s u w op =
      meetStep e s op x.id.val false u w (rest u) (some s) (ArgOk x.id.val u.ins) := by
    have hid : s.barId e (.reg a) = some x.id := by
      simp only [TState.barId,TState.val,id,Option.bind_eq_bind,Option.bind_some]
      cases x <;> rfl
    have hsz : e.ctaSize = 384 := by
      change 32 * ((k.nthreads + 31) / 32) = 384
      rw [h.nthreads]
    have hw : weight e = 1 := by unfold weight e; rw [h.peers t]; split <;> rfl
    have hc : e.barCount (x.count % 2 ^ 32) true = some x.size := by
      cases x <;> simp [Env.barCount, hsz, Bar.count, Bar.size]
    have hk : x.count % 2 ^ 32 = x.count := by cases x <;> rfl
    change ((s.barId e (.reg a)).bind fun id => (s.regs c).bind fun cnt =>
      (e.barCount (cnt % 2 ^ 32) true).bind fun c => _) = _
    rw [hid,num,Option.bind_some,Option.bind_some,hc,Option.bind_some,hw,hk]
    rfl
  rcases hn with hv | hf
  · obtain ⟨u,v,ht⟩ := took fetch rfl hv
    rw [step] at ht
    obtain ⟨rfl,-⟩ := Walk.meet_result h hs rfl rfl ht
    unfold Tree.meetRecord
    split
    · exact .inr ⟨x,u,mem,rfl⟩
    · exact .inl ⟨by simp,by simp⟩
  · have can : Can e s op := by
      refine ⟨.all,.all,?_⟩
      rw [step]
      exact Walk.meet_can rfl rfl
    obtain ⟨_,_,hv⟩ := can.valid fetch rfl
    exact (hf.noStep.2 _ _ hv).elim

end Lachesis.SparseAttention.Named
#print axioms Lachesis.SparseAttention.Named.resolve
