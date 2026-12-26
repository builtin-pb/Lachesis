import Tools.Decode.Notes
import Tools.Decode.Body
/-! # A kernel's decoding, from what its parts give -/
namespace Lachesis.Shape
open Front

/-! ## The folds over a body, from its notes -/

/-- A body's statements. -/
def stmtsOf (xs : List BItem) : List Stmt := xs.filterMap fun | .stmt s => some s | _ => none

private theorem fold {α : Type} {xs : List BItem} {n : Note} (f : Note → List α) (g : BItem → List α) (h0 : f {} = []) (ha : ∀ a b, f (a.add b) = f a ++ f b)
    (hg : ∀ x, f (noteOf x) = g x) (h : xs.foldr (fun x n => (noteOf x).add n) {} = n) : xs.flatMap g = f n := by
  subst h
  induction xs with
  | nil => exact h0.symm
  | cons x xs ih => rw [List.foldr_cons, ha, ← ih, List.flatMap_cons, hg]

variable {xs : List BItem} {n : Note}

theorem launched_of (h : xs.foldr (fun x n => (noteOf x).add n) {} = n) : launchedUsedOf xs = n.launched.eraseDups := by
  rw [← fold (·.launched) _ rfl (fun _ _ => rfl) (fun _ => rfl) h, launchedUsedOf, List.filterMap_flatMap]
  congr 2; funext x
  cases x with
  | stmt s => simp only [bodyWords, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  | _ => rfl

private theorem stmts_flatMap {α : Type} (f : Stmt → List α) : (stmtsOf xs).flatMap f = xs.flatMap fun | .stmt s => f s | _ => [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [stmtsOf]

theorem peers_of (h : xs.foldr (fun x n => (noteOf x).add n) {} = n) : needsPeers (stmtsOf xs) = !n.peers.isEmpty := by
  have e := fold (·.peers) (fun | .stmt s => if s.ctaGroup == some "cta_group::2" then [()] else [] | _ => []) rfl (fun _ _ => rfl) (fun x => by cases x <;> rfl) h
  rw [← stmts_flatMap (fun s => if s.ctaGroup == some "cta_group::2" then [()] else [])] at e
  rw [← e, needsPeers]
  generalize stmtsOf xs = l
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.any_cons, List.flatMap_cons, ih]
    cases s.ctaGroup == some "cta_group::2" <;> simp

theorem group_of (h : xs.foldr (fun x n => (noteOf x).add n) {} = n) {b : Bool} (g : n.groups.eraseDups.length ≤ 1)
    (e : (n.groups.eraseDups == ["cta_group::2"]) = b) : kernelGroup (stmtsOf xs) = .ok b := by
  have : (stmtsOf xs).filterMap (fun s => if s.op.head? == some "tcgen05" then s.ctaGroup else none) = n.groups := by
    rw [← fold (·.groups) (fun | .stmt s => (if s.op.head? == some "tcgen05" then s.ctaGroup else none).toList | _ => []) rfl (fun _ _ => rfl) (fun x => by cases x <;> rfl) h,
      List.filterMap_eq_flatMap_toList, stmts_flatMap]
  simp only [kernelGroup, this]
  rw [ite_eq_right (by omega), e]; rfl

/-- What `registerPool` makes of the counts. -/
def poolOk (dirs : List PTX.EntryDir) (b : Option Nat) (ns : List (Bool × Nat)) : Bool :=
  match dirs.findSome? (fun | .maxnreg r => some r | _ => none), b with
  | some r, some b => !ns.any fun (inc, n) => inc && min b wgThreads * n + (b - wgThreads) * ns.foldl (fun m x => min m x.2) r > b * r
  | _, _ => true

theorem pool_of (h : xs.foldr (fun x n => (noteOf x).add n) {} = n) {dirs b} (e : poolOk dirs b n.pool = true) : registerPool dirs b (stmtsOf xs) = .ok () := by
  have : (stmtsOf xs).filterMap (fun s => if s.op.head? == some "setmaxnreg" then (s.opds.head?.bind rawLit?).map ((s.op.contains "inc", ·.toNat)) else none) = n.pool := by
    rw [← fold (·.pool) (fun | .stmt s => (if s.op.head? == some "setmaxnreg" then (s.opds.head?.bind rawLit?).map ((s.op.contains "inc", ·.toNat)) else none).toList | _ => [])
      rfl (fun _ _ => rfl) (fun x => by cases x <;> rfl) h, List.filterMap_eq_flatMap_toList, stmts_flatMap]
  unfold registerPool
  unfold poolOk at e
  rw [this]
  generalize (dirs.findSome? fun | .maxnreg r => some r | _ => none) = r at e ⊢
  cases r <;> cases b <;> try rfl
  simp only [Bool.not_eq_true'] at e ⊢
  simp only [e]; rfl

/-! ## Names of variables -/

/-- Every variable is named, or among those known not to be. -/
def allNamed (ds : List Decl) (used U : List String) : Bool := (ds.flatMap (·.items)).all fun i => used.contains i.name || U.contains i.name

/-- The variables named, by their names in the layout. -/
def namedIn (ds : List Decl) (used : List String) : List String := ((ds.flatMap (·.items)).filter fun i => used.contains i.name).map (·.id)

/-- No name of `S` is another variable's or among `others`. -/
def sharedOnce (ds : List Decl) (others S : List String) : Bool := S.all fun x => Nat.ble (((ds.flatMap (·.items)).map (·.name) ++ others).count x) 1

theorem namedOf_of {U S used named others : List String} {ds : List Decl} (h : Notes U S xs n used)
    (hS : (ds.filter (·.space == "shared")).flatMap (fun d => d.items.map (·.name)) = S)
    (hc : sharedOnce ds others S = true)
    (hv : allNamed ds used U = true)
    (r : namedIn ds used = named) : namedOf ds others xs = .ok named := by
  unfold sharedOnce at hc
  unfold allNamed at hv
  unfold namedIn at r
  unfold namedOf
  simp only [hS]
  have none_ : S.find? (fun x => ((ds.flatMap (·.items)).map (·.name) ++ others ++ xs.flatMap ownNames).count x > 1) = none := by
    refine List.find?_eq_none.2 fun x hx => ?_
    have a := Nat.le_of_ble_eq_true (List.all_eq_true.1 hc x hx)
    have b := List.count_eq_zero.2 (h.own x hx)
    simp only [gt_iff_lt, decide_eq_true_eq]
    rw [List.count_append]
    omega
  have words : (ds.flatMap (·.items)).filter (fun i => (bodyWords xs).contains i.name) = (ds.flatMap (·.items)).filter fun i => used.contains i.name := by
    refine List.filter_congr fun i hi => ?_
    have := List.all_eq_true.1 hv i hi
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    simp only [Bool.or_eq_true, List.contains_iff_mem] at this
    exact ⟨fun m => this.resolve_right fun u => h.not _ u m, h.used _⟩
  erw [none_]
  show Except.ok (((ds.flatMap (·.items)).filter fun i => (bodyWords xs).contains i.name).map (·.id)) = _
  rw [words, r]

private def itemNames (ds : List Decl) : List String := ds.flatMap fun d => d.items.map (·.name)

private theorem run_cons {σ α β : Type} (f : α → StateM σ β) (x : α) (l : List α) (s : σ) : ((x :: l).mapM f : StateM σ (List β)) s =
    ((f x s).1 :: ((l.mapM f : StateM σ (List β)) (f x s).2).1, ((l.mapM f : StateM σ (List β)) (f x s).2).2) := by
  rw [List.mapM_cons]; rfl

private theorem apart_items {l : List Item} {seen : List String} (hid : ∀ i ∈ l, i.id = i.name) (hn : ((l.map (·.name)) ++ seen).Nodup) :
    (l.mapM fun i => modifyGet fun seen =>
      ({ i with id := if seen.contains i.name then s!"{i.name}@{seen.length}" else i.name }, i.name :: seen) : StateM (List String) (List Item)) seen =
      (l, (l.map (·.name)).reverse ++ seen) := by
  induction l generalizing seen with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, not_or] at hn
    have a : seen.contains i.name = false := by simpa using hn.1.2
    have ih := ih (seen := i.name :: seen) (fun j hj => hid j (.tail _ hj)) (by
      rw [List.nodup_append] at hn ⊢
      refine ⟨hn.2.1, List.nodup_cons.2 ⟨hn.1.2, hn.2.2.1⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact fun e => hn.1.1 (e ▸ hx)
      · exact hn.2.2.2 x hx y hy)
    rw [run_cons]
    have s2 : ∀ f : List String → Item × List String, (modifyGet f : StateM (List String) Item) seen = f seen := fun _ => rfl
    have := hid i (.head _)
    simp only [s2, a, Bool.false_eq_true, ite_false, ih]
    cases i
    simp_all

private theorem apart_of {d : Decl} {seen : List String} (hid : ∀ i ∈ d.items, i.id = i.name) (hn : ((d.items.map (·.name)) ++ seen).Nodup) :
    apart d seen = (d, (d.items.map (·.name)).reverse ++ seen) := by
  have e : ∀ s, apart d s = (let p := (d.items.mapM fun i => modifyGet fun seen =>
      ({ i with id := if seen.contains i.name then s!"{i.name}@{seen.length}" else i.name }, i.name :: seen) : StateM (List String) (List Item)) s; ({ d with items := p.1 }, p.2)) := fun _ => rfl
  rw [e, apart_items hid hn]

private theorem nodup_next {a b c : List String} (h : (a ++ b ++ c).Nodup) : (a ++ c).Nodup ∧ (b ++ (a.reverse ++ c)).Nodup := by
  refine ⟨?_, (List.Perm.nodup_iff ?_).1 h⟩
  · rw [List.append_assoc] at h
    exact h.sublist ((List.sublist_append_right _ _).append_left _)
  · rw [← List.append_assoc]
    exact (List.perm_append_comm.trans ((List.reverse_perm _).symm.append_left _)).append_right _

private theorem apart_all {l : List Decl} {seen : List String} (hid : ∀ d ∈ l, ∀ i ∈ d.items, i.id = i.name) (hn : (itemNames l ++ seen).Nodup) :
    (l.mapM apart : StateM (List String) (List Decl)) seen = (l, (itemNames l).reverse ++ seen) := by
  induction l generalizing seen with
  | nil => rfl
  | cons d l ih =>
    have e : itemNames (d :: l) = d.items.map (·.name) ++ itemNames l := rfl
    rw [e] at hn ⊢
    have ⟨a, b⟩ := nodup_next hn
    rw [run_cons, apart_of (hid d (.head _)) a, ih (fun x hx => hid x (.tail _ hx)) b]
    simp

private def apartItem : BItem → StateM (List String) BItem := fun | .decl d => if d.laid then .decl <$> apart d else pure (.decl d) | it => pure it

private theorem apartIn_eq (xs : List BItem) : apartIn xs = xs.mapM apartItem := by
  unfold apartIn; congr 1

private theorem apart_body {seen : List String} (hid : ∀ d ∈ bodyVars xs, ∀ i ∈ d.items, i.id = i.name) (hn : (itemNames (bodyVars xs) ++ seen).Nodup) :
    (apartIn xs seen).1 = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    have keep : ∀ (x : BItem), (∀ d, x = .decl d → d.laid = false) → bodyVars (x :: xs) = bodyVars xs := by
      intro x hx; cases x <;> simp_all [bodyVars]
    have go : ∀ (x' : BItem) (s : List String), apartItem x seen = (x', s) → (apartIn (x :: xs) seen).1 = x' :: (apartIn xs s).1 := by
      intro x' s h
      rw [apartIn_eq, apartIn_eq, run_cons, h]
    cases x with
    | decl d =>
      cases l : d.laid with
      | false =>
        rw [keep (.decl d) (by simp [l])] at hid hn
        rw [go (.decl d) seen (by simp only [apartItem, l]; rfl), ih hid hn]
      | true =>
        have e : bodyVars (.decl d :: xs) = d :: bodyVars xs := by simp [bodyVars, l]
        rw [e] at hid hn
        have ⟨a, b⟩ := nodup_next (show (d.items.map (·.name) ++ itemNames (bodyVars xs) ++ seen).Nodup from hn)
        have h := apart_of (hid d (.head _)) a
        rw [go (.decl d) ((d.items.map (·.name)).reverse ++ seen) (by
          simp only [apartItem, l, ite_true]
          show (BItem.decl (apart d seen).1, (apart d seen).2) = _
          rw [h]), ih (fun x hx => hid x (.tail _ hx)) b]
    | _ =>
      rw [keep _ (by simp)] at hid hn
      rw [go _ seen rfl, ih hid hn]

/-- Declarations whose variables each keep their name in the layout (`apart`): all different. -/
def oneName (ds : List Decl) : Bool := ds.all (fun d => d.items.all fun i => i.id == i.name) && allNe ((ds.flatMap (·.items)).map (·.name))
where allNe : List String → Bool
  | [] => true
  | s :: l => !l.contains s && allNe l

private theorem nodup_of {l : List String} (h : oneName.allNe l = true) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons s l ih =>
    simp only [oneName.allNe, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.2 ⟨by simpa using h.1, ih h.2⟩

theorem apart_same {mods ps : List Decl} (h : oneName (mods ++ ps ++ bodyVars xs) = true) :
    ((do pure (← mods.mapM apart, ← ps.mapM apart, ← apartIn xs) : StateM (List String) _).run []).1 = (mods, ps, xs) := by
  simp only [oneName, Bool.and_eq_true] at h
  have hid : ∀ d ∈ mods ++ ps ++ bodyVars xs, ∀ i ∈ d.items, i.id = i.name := fun d hd i hi => by
    simpa using List.all_eq_true.1 (List.all_eq_true.1 h.1 d hd) i hi
  have hn := nodup_of h.2
  rw [List.map_flatMap] at hn
  have hn : (itemNames mods ++ (itemNames ps ++ itemNames (bodyVars xs)) ++ []).Nodup := by
    simpa [itemNames, List.flatMap_append, Function.comp_def] using hn
  have ⟨a, b⟩ := nodup_next hn
  have ⟨a', b'⟩ := nodup_next b
  have m := apart_all (fun d hd => hid d (by simp [hd])) a
  have p := apart_all (l := ps) (fun d hd => hid d (by simp [hd])) a'
  have c := apart_body (xs := xs) (fun d hd => hid d (by simp [hd])) b'
  have p' : ((ps.mapM apart : StateM (List String) (List Decl)) ((mods.mapM apart : StateM (List String) (List Decl)) []).2).1 = ps := by
    rw [m]; exact congrArg Prod.fst p
  have c' : (apartIn xs ((ps.mapM apart : StateM (List String) (List Decl)) ((mods.mapM apart : StateM (List String) (List Decl)) []).2).2).1 = xs := by
    rw [m]; simp only; rw [p]; exact c
  have m' : ((mods.mapM apart : StateM (List String) (List Decl)) []).1 = mods := congrArg Prod.fst m
  show (((mods.mapM apart : StateM (List String) (List Decl)) []).1, ((ps.mapM apart : StateM (List String) (List Decl)) ((mods.mapM apart : StateM (List String) (List Decl)) []).2).1,
    (apartIn xs ((ps.mapM apart : StateM (List String) (List Decl)) ((mods.mapM apart : StateM (List String) (List Decl)) []).2).2).1) = _
  rw [c', p', m']

/-! ## The whole decoding -/

/-- **A kernel decodes to `d`**, from: its parsed module; the notes of its body; its variables laid out; its body read; and
the code assembled. -/
theorem decode_of {text nm : String} {dep : Bool} {target : PTX.Target} {tops : List Top} {ps mods : List Decl} {dirs : List PTX.EntryDir}
    {body : List BItem} {U S used named : List String} {n : Note} {us : List (String × PTX.SReg)} {paired : Bool} {V : Vars} {module pframe : Frame}
    {b : Body} {x y : Nat} {fr : Frame} {rs : List (Option Nat)} {w : Warned} {code : List (Guard Reg × Instr Reg)} {starts : List Nat}
    (parsed : ∃ ts raw v, lex text = some (.word ".version" :: .word v :: .word ".target" :: ts) ∧ targetOf ts = .ok (target, raw) ∧ topsOf raw = .ok tops)
    (size : tops.filterMap (fun | .addressSize n => some n | _ => none) = [64])
    (entry : tops.filterMap (fun | .entry nm ps dirs body => some (nm, ps, dirs, body) | _ => none) = [(nm, ps, dirs, body)])
    (agree : PTX.conflict dirs = .ok ()) (hd : tops.filterMap (fun | .decl d => some d | _ => none) = mods) (notes : Notes U S body n used)
    (pool : poolOk dirs (dirs.findSome? fun | .reqntid e | .maxntid e => some (PTX.vol e) | _ => none) n.pool = true)
    (group : n.groups.eraseDups.length ≤ 1) (group' : (n.groups.eraseDups == ["cta_group::2"]) = paired)
    (launch : PTX.Launchable dirs (!n.peers.isEmpty) ((PTX.reqCluster dirs).getD (if (!n.peers.isEmpty) = true then (2, 1, 1) else (1, 1, 1)))
      ((dirs.findSome? fun | .reqntid e => some e | _ => none).getD (1, 1, 1)) ((PTX.reqCluster dirs).getD (if (!n.peers.isEmpty) = true then (2, 1, 1) else (1, 1, 1))))
    (spaces : mods.all (fun d => d.space != "param" && d.space != "reg" && d.space != "const") = true)
    (decls : checkVarDecls mods ps body (some nm) = .ok ())
    (names : oneName (mods ++ ps ++ bodyVars body) = true)
    (hnamed : namedOf (ps ++ bodyVars body ++ mods) [nm] body = .ok named)
    (hV : Vars.of (ps ++ bodyVars body ++ mods) named = .ok V) (hused : n.launched.eraseDups = us)
    (hmod : mods.flatMap (varFrame V) = module) (hps : ps.flatMap (varFrame V) = pframe)
    (hread : readBody ⟨fun _ => none, (launchedSlots us).1, false, dep⟩ V [[], pframe, module] us.length body 1 (launchedSlots us).2 = .ok ((b, x, y, fr), ⟨rs, w⟩))
    (hcode : codeOf [b] = .ok (code, starts)) :
    decodeKernelText text none dep = .ok
      { body := code, sregs := us.map (·.2), V
        ext := (((ps ++ bodyVars body ++ mods).filter (·.linkage == some "extern")).flatMap (·.items.map (·.id))).find? named.contains
        target, dirs, peers := !n.peers.isEmpty, paired, warned := w } := by
  obtain ⟨ts, raw, v, lexed, targeted, parsed⟩ := parsed
  unfold decodeKernelText
  have ok_bind : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a := fun _ _ => rfl
  simp only [lexed, targeted, ok_bind, parsed, Option.all_none, ite_true]
  erw [size, entry]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [show (pure (nm, ps, dirs, body) : Except String _) = .ok (nm, ps, dirs, body) from rfl, ok_bind]
  simp only [agree, ok_bind]
  have nt := notes.note
  erw [hd, pool_of nt pool, ok_bind, group_of nt group group', ok_bind, peers_of nt]
  have sp := List.all_eq_true.1 spaces
  simp only [Bool.and_eq_true, bne_iff_ne] at sp
  have np : mods.any (·.space == "param") = false := by simpa using fun d hd => (sp d hd).1.1
  have nr : mods.any (·.space == "reg") = false := by simpa using fun d hd => (sp d hd).1.2
  have nc : mods.filter (·.space != "const") = mods := List.filter_eq_self.2 fun d hd => by simpa using (sp d hd).2
  have len : (launchedSlots us).2.regs.length = us.length := by simp [launchedSlots]
  have ap := apart_same names
  erw [ite_eq_right (not_not.2 launch)]
  rw [np, nr, decls, nc, ok_bind]
  simp only [Bool.false_eq_true, ite_false]
  generalize StateT.run _ _ = q at ap ⊢
  obtain ⟨⟨m', p', b'⟩, _⟩ := q
  cases ap
  simp only [hnamed, ok_bind, hV, launched_of nt, hused, hmod, hps, len]
  rw [show StateT.run (readBody _ _ _ _ _) _ = _ from hread, ok_bind, hcode]
  rfl

end Lachesis.Shape
