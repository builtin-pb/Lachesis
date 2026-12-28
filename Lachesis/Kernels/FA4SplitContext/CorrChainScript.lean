import Kernels.FA4SplitContext.CorrChainGuard

/-! # Every accumulator product in the matrix script is guarded -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Prepare Tile Matrix
open Tile.Loader (NoCopy Quiet)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {win : Fin 32} {x u i j k n pc st b off : Nat}

private theorem group {fn} : NoCopy (Matrix.collective e pc n fn) := by
  rintro _ _ ⟨_,_,_,_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> rfl

attribute [local simp] NoCopy.load NoCopy.twin NoCopy.quad NoCopy.wait NoCopy.arrive NoCopy.endStep
  NoCopy.fence NoCopy.meeting NoCopy.wg NoCopy.bar NoCopy.waitStart NoCopy.init
  Quiet.nil Quiet.cons Quiet.append Unissued.named group

private theorem head : Quiet (Matrix.opening c p t) := by
  unfold Matrix.opening Matrix.acquire Matrix.scan Matrix.inputs Matrix.countRead Prepare.fetch
  split_ifs <;> simp [Tile.arguments,prologue,Tile.rounds]

private theorem branch : Quiet (Matrix.choices (S.prog.env t) c (params t) b ++
    Matrix.offsets c (words c p.ℓ) b) := by
  unfold Matrix.choices Matrix.prior
  split <;> simp [Matrix.offsets]

private theorem finish : Quiet (Matrix.close e x) := by simp [Matrix.close]

theorem rest : Quiet (Matrix.resting c p t) :=
  Quiet.append.mpr ⟨head,Quiet.cons.mpr ⟨NoCopy.load,finish⟩⟩

private theorem signals : Checked x (give e win pc x off) := by
  unfold give
  apply Checked.before _ NoCopy.meeting
  intro i y get
  have hit := List.mem_of_getElem? get
  unfold only at hit
  split at hit
  · obtain rfl := List.mem_singleton.mp hit
    exact .inl (.inr (.inl ⟨_,_,rfl⟩))
  contradiction

private theorem dots (hu : u<2) : Checked x (Matrix.scores e win pc x u st) := by
  unfold Matrix.scores
  apply Checked.before _ NoCopy.meeting
  apply Checked.before _ NoCopy.fence
  intro i y get
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp (List.mem_of_getElem? get)
  unfold only at hit
  split at hit
  · obtain rfl := List.mem_singleton.mp hit
    exact .inl (.inr (.inr ⟨_,_,_,_,hu,rfl⟩))
  contradiction

private theorem initial : Checked x (initialScores e win x i k ++ nextScores e win x i k) := by
  refine Checked.append ?_ ?_
  · exact (((((dots (by decide : 0<2)).append signals).before NoCopy.meeting).before
      NoCopy.meeting).before NoCopy.wait).before NoCopy.wait
  exact ((((dots (by decide : 1<2)).append signals).append signals).before
    NoCopy.meeting).before NoCopy.wait

private theorem first (e : Env Reg Location) (win : Fin 32) (x k j : Nat) :
    Checked x (Matrix.lower e win x k j) := by
  let v := 2*k+1
  have a := leader_packet (e:=e) (win:=win) (x:=x) (p:=1818) (pc:=1807) (st:=v%4)
    (par:=k%2) (j:=j) (odd:=Phase.odd .parity (k%2))
    (xs:=[exchange e 1814 (fun _ => 32),exchange e 1815 (fun _ => loV (v%4)),
      exchange e 1817 (fun _ => 128)]) (by decide : 0<2) (by simp)
  have b : Checked x [observe 1847 (shared x (fullOff (v+1)) 8) (Phase.odd .parity (consumer (v+1))),
      exchange e 1853 (fun _ => loK ((v+1)%4))] := checked_of_quiet (by simp)
  have c := dots (e:=e) (win:=win) (x:=x) (pc:=1855) (st:=(v+1)%4) (by decide : 0<2)
  have d := signals (e:=e) (win:=win) (x:=x) (pc:=1932) (off:=96)
  exact (((a.append b).append c).append d).before NoCopy.wait

private theorem second (e : Env Reg Location) (win : Fin 32) (x k j : Nat) :
    Checked x (Matrix.upper e win x k j) := by
  let v := 2*k+1
  have a := leader_packet (e:=e) (win:=win) (x:=x) (p:=1941) (pc:=1936) (st:=v%4)
    (par:=k%2) (j:=j) (odd:=Phase.odd .parity (k%2))
    (xs:=[exchange e 1938 (fun _ => 96),exchange e 1940 (fun _ => 256)]) (by decide : 1<2) (by simp)
  have b := signals (e:=e) (win:=win) (x:=x) (pc:=1962) (off:=emptyOff v)
  have c := dots (e:=e) (win:=win) (x:=x) (pc:=1967) (st:=(v+1)%4) (by decide : 1<2)
  have d := signals (e:=e) (win:=win) (x:=x) (pc:=2044) (off:=104)
  exact (((a.append b).append c).append d).append
    (signals (e:=e) (win:=win) (x:=x) (pc:=2048) (off:=emptyOff (v+1)))

private theorem last : Checked x (Matrix.lastPair e win x k j) := by
  let v := 2*k+1
  have a := signals (e:=e) (win:=win) (x:=x) (pc:=2063) (off:=16)
  have b := signals (e:=e) (win:=win) (x:=x) (pc:=2067) (off:=24)
  have low := leader_packet (e:=e) (win:=win) (x:=x) (p:=2086) (pc:=2075) (st:=v%4)
    (par:=k%2) (j:=j) (odd:=Phase.odd .parity (k%2))
    (xs:=[exchange e 2082 (fun _ => 32),exchange e 2083 (fun _ => loV (v%4)),
      exchange e 2085 (fun _ => 128)]) (by decide : 0<2) (by simp)
  have hi := leader_packet (e:=e) (win:=win) (x:=x) (p:=2116) (pc:=2111) (st:=v%4)
    (par:=k%2) (j:=j) (odd:=Phase.odd .parity (k%2))
    (xs:=[exchange e 2113 (fun _ => 96),exchange e 2115 (fun _ => 256)]) (by decide : 1<2) (by simp)
  have c := signals (e:=e) (win:=win) (x:=x) (pc:=2107) (off:=160)
  have d := signals (e:=e) (win:=win) (x:=x) (pc:=2137) (off:=168)
  have end_ := signals (e:=e) (win:=win) (x:=x) (pc:=2141) (off:=emptyOff v)
  have start : Checked x [observe 2074 (shared x (fullOff v) 8) (Phase.odd .parity (consumer v))] :=
    checked_of_quiet (by simp)
  have chain := ((((((a.append b).append start).append low).append c).append hi).append d).append end_
  apply Checked.before _ NoCopy.fence
  simpa only [Matrix.lastPair,v,List.append_assoc,List.cons_append,List.nil_append] using chain

private theorem middle : Checked x (Matrix.rounds e win x k j n) := by
  induction n generalizing k j with
  | zero => exact last
  | succ n ih => exact ((first e win x k j).append (second e win x k j)).append ih

theorem work : Checked t.2.1.val (Matrix.working c p f t b) := by
  unfold Matrix.working Matrix.visit
  obtain ⟨choices,offs⟩ := Quiet.append.mp (branch (c:=c) (t:=t) (p:=p) (b:=b))
  refine Checked.append (Checked.append ?_ (checked_of_quiet ?_)) (checked_of_quiet finish)
  · exact (((checked_of_quiet head).append (checked_of_quiet choices)).append
      (checked_of_quiet offs)).append (initial.append middle)
  simp [Matrix.pickup]

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.work
