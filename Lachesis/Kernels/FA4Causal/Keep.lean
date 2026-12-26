import Kernels.FA4Causal.KeepData
import Kernels.FA4Causal.RulesSeg

/-! # The table checked: what one line does to the registers it speaks of

Every check is by the kernel, over all lines. `x` is the thread's number, `v` the stage (below 3) that the one stage register alive holds, `n` the number of answers noted, `pt` the part of the round.
-/

namespace Lachesis.FA4Causal
open Front Flow

/-! ## Reading the table -/

def Holds.at : Holds → Nat → Nat → Nat
  | .con n, _, _ => n
  | .tid f, x, _ => f x
  | .stg f, _, v => f v
  | .root, _, v => v
def Row.live (e : Row) (p : Nat) : Bool := Nat.ble e.a p && Nat.blt p e.b
def Row.fixed (e : Row) : Bool := match e.v with | .con _ => true | _ => false
def Row.byTid (e : Row) : Bool := match e.v with | .con _ | .tid _ => true | _ => false
def Row.byStage (e : Row) : Bool := match e.v with | .tid _ => false | _ => true
def Row.isRoot (e : Row) : Bool := match e.v with | .root => true | _ => false
/-- What register `r` holds before line `p`, by the rows that `ok` lets pass. -/
def row_ (ok : Row → Bool) (p x v r : Nat) : Option Nat := (tab.find? fun e => Nat.beq e.r r && (e.live p && ok e)).map (·.v.at x v)
/-- An operand's number. -/
def rowS (ok : Row → Bool) (p x v : Nat) : Src Nat → Option Nat
  | .reg r => row_ ok p x v r
  | .imm n => some n
  | .shared n => some n
  | .disp r w j => (row_ ok p x v r).map fun (y : Nat) => ofInt w ((y : Int) + j)
def rowL (ok : Row → Bool) (p x v : Nat) : List (Src Nat) → Option (List Nat)
  | [] => some []
  | a :: as => match rowS ok p x v a, rowL ok p x v as with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-! ## Where a thread is -/

def Zone.has (z : Zone) (x : Nat) : Bool := Nat.ble z.lo (x / 32) && Nat.blt (x / 32) z.hi && (!z.lane || Nat.beq (x % 32) 0)
def Zone.zero (z : Zone) (x : Nat) : Bool := match z.none_ with | 0 => false | 1 => true | 2 => Nat.blt (x / 32) 12 | _ => Nat.ble 8 (x / 32) && Nat.blt (x / 32) 12

/-- The part after line `p`. -/
def next_ (p pt : Nat) : Nat := match p with
  | 647 | 711 => 1
  | 651 => 2
  | 655 => 3
  | 265 | 324 | 657 | 1329 | 4377 | 5782 => 4
  | 282 | 328 | 674 | 1346 | 4394 | 5799 => 5
  | 314 | 331 | 708 | 1369 | 4417 | 5833 => 0
  | _ => pt
def noted_ (p n : Nat) : Nat := if noteLines.any (Nat.beq p) then n + 1 else n

/-! ## The checks

Reading a line costs the kernel some milliseconds, so each check goes over the lines once.
-/

/-- The line before a row gives it. -/
noncomputable def rowGiven (e : Row) : Bool := Nat.beq e.a 0 || match line (e.a - 1), e.v with
  | (none, .alu o r as), .con n => Nat.beq r e.r && as.length == o.arity && sure o && (rowL Row.fixed (e.a - 1) 0 0 as).any fun ns => Nat.beq (o.apply ns) n
  | (none, .alu o r as), .tid f => Nat.beq r e.r && as.length == o.arity && sure o && (List.range 512).all fun x => !(zone (e.a - 1)).has x || (rowL Row.byTid (e.a - 1) x 0 as).any fun ns => Nat.beq (o.apply ns) (f x)
  | (none, .alu o r as), .stg f => Nat.beq r e.r && as.length == o.arity && sure o && !restage.any (Nat.beq (e.a - 1)) && (List.range 3).all fun v => (rowL Row.byStage (e.a - 1) 0 v as).any fun ns => Nat.beq (o.apply ns) (f v)
  | (none, .alu o r as), .root => Nat.beq r e.r && as.length == o.arity && sure o && restage.any (Nat.beq (e.a - 1)) && (List.range 3).all fun v => (rowL Row.byStage (e.a - 1) 0 v as).any fun ns => Nat.blt (o.apply ns) 3
  | (none, .mapa r a (.imm 0)), .con n => Nat.beq r e.r && Nat.blt n (2 ^ 24) && (rowS Row.fixed (e.a - 1) 0 0 a).any (Nat.beq n)
  | (none, .shfl _ r ..), _ => Nat.beq r e.r && [22, 25, 26].any (Nat.beq (e.a - 1))
  | _, _ => false
theorem rows_given : tab.all rowGiven = true := by decide +kernel

/-- The registers that the table speaks of, a bit each. -/
def mask : Nat := 49063826127459484145959738011218918255844128716751640147459551641326604283624822424270036803954755655765546128180764352364782599871530047124655111316956666285130863985096742438301754322806270083584514382841019502600232478070485714010077098981375888012921541170500697797199439264971856344305360173625165202072569936795712511838137331545566662517828499254057392959638198631724549988069522553292691065282849689912270757296565698577210625285594205973773674474966599548175904130671829736056734645775375115221094257608379276983925072147974806952735233895168796074054711053999571585566339270996911090985556218119643650837069297476934535630306952381732805618853534579432046204062057276678217355333483719430717934705367449871693117286526104843099018826273652445628029215739840133838315508480712150041001773331620549468425721338601713579275326293678249443055297284827852506756914254333698841967596733822954202794261385478380712886135970836769937514991227563908536424414729160873681563912831352641409800015543441637543667068208638662068800541659251319121401488173715581965863676491248587786035199252698169472270233232111636124843739783515711260502365595540705549415270773185476722766656098201256156621269826996555871186253688392928310978709030049581873787006176289410200930531642567950999470896496477435669217847750280821785413485604418325359447022727619930209176657150818450233748234743325663345252937827640604489011277271621880982328425811915375358241582183393500348274170138854972879744637956931571682325939965021898809539286510087727481863953276335794671347714816930015105155960744485670050741656592758561060945994025333154878084166425560074340120291002960075239879948812106740001421614959688717846290195322106069581413997169300406551112590071245668840696472468073504203953368627483806638863297904940496000359398862137498782705155827799780486180011922579854599336838938469582933530290395071495414680903028052941102718285603139060420127951776429756095623105615744024112585785219545521864056321
theorem mask_ok : (tab.all fun e => mask.testBit e.r) = true := by decide +kernel

/-- Line `p`, writing `ds`, writes no register of a row that lives before it and after it. -/
def keepsRows (p : Nat) (ds : List Nat) : Bool := ds.all fun d => !mask.testBit d || tab.all fun e => !Nat.beq e.r d || !(Nat.ble e.a p && Nat.blt (p + 1) e.b)
/-- Who jumps from `p` to a line where a row lives comes from one where it lives; a stage may live there by another row. -/
def jumpsRows (p q : Nat) : Bool := tab.all fun e => !e.live q || e.live p || (e.isRoot && tab.any fun e' => e'.isRoot && Nat.beq e'.r e.r && e'.live p)
/-- From line `p` to line `q`, by those whose guard `g`, if the table knows it, says so. -/
def zoneTo (p q : Nat) (g : Option (Nat × Bool)) (taken : Bool) : Bool := Nat.beq (zone p).a (zone q).a || (List.range 512).all fun x =>
  !(zone p).has x || (match g with | some (r, _) => (row_ Row.byTid p x 0 r).any fun y => (y != 0) != taken | none => false) || ((zone q).has x && (!(zone q).zero x || (zone p).zero x))
/-- A line that is no letter leaves the part as it is. -/
def plain (p : Nat) : Bool := Nat.beq (next_ p 0) 0 && Nat.beq (next_ p 4) 4 && Nat.beq (next_ p 5) 5
def partTo (p q : Nat) : Bool := match part_ p, part_ q with
  | (a, lo, hi), (a', lo', hi') => (Nat.beq a a' && plain p) || (Nat.beq lo' 0 && Nat.beq hi' 5) || (List.range 6).all fun pt => (if Nat.beq (zone p).none_ 1 then !Nat.beq pt 0 else !(Nat.ble lo pt && Nat.ble pt hi)) || (Nat.ble lo' (next_ p pt) && Nat.ble (next_ p pt) hi')
def parTo (p q : Nat) (l : Flow.Line) : Bool := (parAt q).all fun e =>
  (!(Instr.dsts l.2).any (Nat.beq e.1) && (parAt p).any fun e' => Nat.beq e'.1 e.1 && Nat.beq e'.2 (bif noteLines.any (Nat.beq p) then 1 - e.2 else e.2)) ||
  (!noteLines.any (Nat.beq p) && (match l with | (none, .alu (.xor 32) r [.reg r', .imm 1]) => Nat.beq r e.1 && Nat.beq r' e.1 | _ => false) && (parAt p).any fun e' => Nat.beq e'.1 e.1 && Nat.beq e'.2 (1 - e.2)) ||
  (!(Instr.dsts l.2).any (Nat.beq e.1) && !noteLines.any (Nat.beq p) && Nat.beq (zone p).none_ 1 && (row_ Row.fixed p 0 0 e.1).any (Nat.beq e.2)) ||
  (!noteLines.any (Nat.beq p) && Nat.beq (zone p).none_ 1 && match l with | (none, .alu .mov r [.imm c]) => Nat.beq r e.1 && Nat.beq c e.2 | _ => false)
def edge (p q : Nat) (l : Flow.Line) (taken : Bool) : Bool := zoneTo p q l.1 taken && partTo p q && parTo p q l
def lineOk_ (p : Nat) (l : Flow.Line) : Bool := keepsRows p (Instr.dsts l.2) && match l with
  | (none, .bra q) => jumpsRows p q && edge p q l true
  | (some g, .bra q) => jumpsRows p q && edge p q l true && edge p (p + 1) l false
  | (_, .exit) => true
  | (none, .brx ..) => false
  | (some _, .brx ..) => false
  | _ => Nat.beq p 5839 || edge p (p + 1) l true

noncomputable def thousand (a : Nat) : Bool := (List.range 1000).all fun i => match line (a + i) with | (g, i') => !Nat.blt (a + i) 5840 || lineOk_ (a + i) (g, i')
theorem ok0 : thousand 0 = true := by decide +kernel
theorem ok1 : thousand 1000 = true := by decide +kernel
theorem ok2 : thousand 2000 = true := by decide +kernel

/-- Small facts of the tables. -/
theorem restage_ok : (restage.all fun p => tab.all fun e => e.byTid || !(Nat.ble e.a p && Nat.blt (p + 1) e.b)) = true ∧ (restage.all fun p => (tab.filter fun e => !e.byTid && e.live (p + 1)).length == 1) = true := by decide +kernel
theorem letters_late : ((List.range 5840).all fun p => (plain p && !noteLines.any (Nat.beq p)) || Nat.beq (zone p).none_ 0) = true := by decide +kernel
end Lachesis.FA4Causal
