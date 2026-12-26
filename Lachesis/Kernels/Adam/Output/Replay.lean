import Kernels.Adam.Thread
import Proofs.Kit.Value.Registers

/-!
# Following the checked scalar path of a complete run

The safety proof supplies the same transfers and branch decisions. On a complete tape the entire checked path runs, and the register-origin scan can read its arithmetic and memory operands.
-/

namespace Lachesis.Adam

open Front Flow

def pathCode (code : List Flow.Line) (p : Path) : List Flow.Line :=
  p.log.map fun (pc,_) => code[pc]?.getD (none,.exit)

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {P Q : StepOut L → Prop} {rules : Rules} {ts : List Transfer} {ρ : Valuation}
  {i pc stop fuel : Nat} {b : Bank} {p : Path}

theorem replay_replies (ht : ∀ t ∈ ts, t.Ok e ρ P Q) (hp : ∀ r ∈ rs, P r) :
    x.Replies i (Segment.config (simplify rules) 0 ts) ρ p.log := by
  intro j z c ds vs cursor _ _ hf ha hr hl
  obtain ⟨a,hget,hret⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_,after⟩ := Transfer.effect (ht a (List.mem_of_getElem? hget)) hret ha hf
  obtain ⟨_,hpc,hres⟩ := after _ _ (x.step (List.getElem?_eq_getElem hl.1))
    (hp _ (List.getElem_mem hl.1))
  exact ⟨hpc,hres⟩

theorem replay (hw : e.window = 0) (hs : rules.Correct ρ)
    (ht : ∀ t ∈ ts, t.Ok e ρ P Q) (hp : ∀ r ∈ rs, P r)
    (hend : Exited e (x.st rs.length)) (hfinal : x.Live rs.length)
    (hi : x.Live i) (hpc : (x.st i).pc = pc) (hb : Holds ρ b (x.st i))
    (hwalk : walk (Segment.config (simplify rules) 0 ts) e.code.toArray stop fuel pc b 0 = some p) :
    x.Follows i ρ p ∧ Origin.Segment x i (pathCode e.code p) := by
  have foll : x.Follows i ρ p := x.follows (by exact hw.symm) hs.sound
    (fun _ => ⟨x.first i,hpc,hb⟩) (by intro pc a h; contradiction) hwalk (replay_replies ht hp)
  have ord := (walk_order hwalk).2.1
  have hlen : i+p.log.length ≤ rs.length := by
    by_contra! h
    have hi0 := hi.1
    let j := rs.length - i
    have hj : j < p.log.length := by omega
    have he : i+j = rs.length := by omega
    cases hpair : p.log[j] with
    | mk q c =>
      have hget : p.log[j]? = some (q,c) := by simpa [hpair] using List.getElem?_eq_getElem hj
      have hp' := (foll.atPC hget (he.symm ▸ hfinal)).1
      have hq : q < e.code.length := by simpa using (ord _ (List.mem_of_getElem? hget)).2
      rw [he] at hp'
      exact (Nat.not_le_of_gt hq) (by simpa only [Exited,hp',List.getElem?_eq_none_iff] using hend)
  refine ⟨foll,⟨hfinal.earlier (by simpa [pathCode] using hlen),?_⟩⟩
  intro j z hz
  obtain ⟨⟨q,c⟩,hget,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [pathCode,List.getElem?_map] using hz)
  have hp' := (foll.atPC hget (hfinal.earlier (by
    have := (List.getElem?_eq_some_iff.mp hget).1
    omega))).1
  have hq : q < e.code.length := by simpa using (ord _ (List.mem_of_getElem? hget)).2
  rw [hp',List.getElem?_eq_getElem hq]
  rfl

theorem seen_load {s s' : State} {r : StepOut L} {sp : Win} {k a : Nat} {fp : List L}
    (hs : Seen e s (some ⟨.load sp k 1,[a]⟩)) (hbytes : e.bytes sp k k a = some fp)
    (hv : Valid e s r s') :
    ∃ d v n, (∃ g u, e.code[s.pc]? = some (g,.ld .weak sp k [d] u)) ∧ Loaded k v n ∧
      r = ⟨[[.acc ⟨fp,.read .weak .ret v⟩]],[]⟩ ∧ s'.regs d = some n := by
  obtain ⟨z,ds,⟨g,hg,hguard⟩,as,data,hp,ha,-⟩ := hs
  have hz : ∃ d u, z = .ld .weak sp k [d] u ∧ as = [u] := by
    fun_cases port z <;> simp_all only [port,Option.some.injEq,Port.mk.injEq,Tag.load.injEq,
      List.length_eq_one_iff,↓reduceIte,reduceCtorEq,false_and]
    rename_i dst u
    obtain ⟨⟨rfl,rfl,d,rfl⟩,rfl,rfl,rfl⟩ := hp
    exact ⟨_,_,rfl,rfl⟩
  obtain ⟨d,u,rfl,rfl⟩ := hz
  obtain ⟨told,pick,hstep⟩ := took hg hguard hv
  have ha' : s.val e u = some a := by simpa [List.mapM_cons,Option.bind_eq_some_iff] using ha
  have helems : e.elems sp k 1 (s.num e u) = some [fp] := by simp [Env.elems_one,TState.num_of_val ha',hbytes]
  obtain ⟨rfl,rfl⟩ := Instr.step_ld hstep helems
  exact ⟨d,_,_,⟨g,u,hg⟩,Val.loads k (told.own 0) (pick.num 0),rfl,by simp [TState.adv]⟩

theorem seen_store {s s' : State} {r : StepOut L} {sp : Space} {k a : Nat} {fp : List L}
    (hs : Seen e s (some ⟨.store sp k 1,[a]⟩)) (hbytes : e.bytes (.sp sp) k k a = some fp)
    (hv : Valid e s r s') :
    ∃ u y, (∃ g addr, e.code[s.pc]? = some (g,.st .weak (.sp sp) k addr [u])) ∧
      s.val e u = some y ∧ r = ⟨[[.acc ⟨fp,.write .weak (y % 2^(8*k))⟩]],[]⟩ := by
  obtain ⟨z,ds,⟨g,hg,hguard⟩,as,data,hp,ha,hd⟩ := hs
  have hz : ∃ addr u, z = .st .weak (.sp sp) k addr [u] ∧ as = [addr] ∧ data = [u] := by
    fun_cases port z <;> simp_all only [port,Option.some.injEq,Port.mk.injEq,Tag.store.injEq,
      List.length_eq_one_iff,↓reduceIte,reduceCtorEq,false_and]
    rename_i addr srcs
    obtain ⟨⟨rfl,rfl,u,rfl⟩,rfl,rfl,rfl⟩ := hp
    exact ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨addr,u,rfl,rfl,rfl⟩ := hz
  obtain ⟨_,_,hstep⟩ := took hg hguard hv
  have ha' : s.val e addr = some a := by simpa [List.mapM_cons,Option.bind_eq_some_iff] using ha
  obtain ⟨y,hy⟩ : ∃ y, s.val e u = some y := by
    simpa [List.mapM_cons,Option.isSome_iff_exists,Option.bind_eq_some_iff] using hd
  have helems : e.elems (.sp sp) k 1 (s.num e addr) = some [fp] := by
    simp [Env.elems_one,TState.num_of_val ha',hbytes]
  refine ⟨u,y,⟨g,addr,hg⟩,hy,?_⟩
  simpa [TState.num_of_val hy] using (Instr.step_st hstep helems).1

#print axioms replay
#print axioms seen_load
#print axioms seen_store

end Lachesis.Adam
