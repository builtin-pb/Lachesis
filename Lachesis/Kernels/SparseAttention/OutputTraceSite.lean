import Kernels.SparseAttention.SoftTraceSite
import Kernels.SparseAttention.OutputPlan

/-! # Positions of the output loads, writes and sends
The position counts items even when the record is empty. The meeting
index advances at the conditional load, wait, barrier and election.
-/

namespace Lachesis.SparseAttention.Output
open Front Lachesis.SparseAttention.Tree

variable {k : KLaunch} {t : Thread k} {r i s j a m off : Nat}
  {live : Bool} {xs : List Tree.Item} {acc vs : Nat → Nat}

def loads (live : Bool) := if live then 2 else 0
def elects (t : Thread k) := if wp t < 2 then 1 else 0
def sends (t : Thread k) := if wp t < 2 ∧ elected t then 1 else 0
def extra (j : Nat) := if j = 3 then 1 else 0
def period (t : Thread k) (live : Bool) := loads live + 10 + elects t + sends t
def meetings (t : Thread k) (live : Bool) := loads live + 1 + elects t

def readSite (t : Thread k) (j : Nat) : Tree :=
  .ask (tcRead t (loadPC j) (Output.tc t j) (cells t j) (fun _ _ => True)) fun _ _ => .done

def vectorSite (t : Thread k) (s j v a : Nat) (acc : Nat → Nat) : Tree :=
  .ask (chunk t.1 (dest s t.2 j v) a (fun z => acc (8*v+z))) fun _ _ => .done

def vectorRecord (t : Thread k) (s j v word : Nat) : Rec :=
  ⟨[[.acc ⟨smBytesAt t.1 (dest s t.2 j v) 16,.write .weak word⟩]],[]⟩

structure Batch (t : Thread k) (r s j a m off : Nat) (live : Bool)
    (xs : List Tree.Item) (acc vs : Nat → Nat) : Prop where
  load : live = true → Soft.Site xs off m (readSite t j)
    (fun x => acc = Soft.tensorWord x.told x.pick)
  ready : live = true → Soft.Site xs (off+1) (m+1) (tcWait t (loadPC j+1) false .done)
  zero : live = false → acc = fun _ => 0
  write : ∀ v < 8, Soft.Site xs (off+loads live+v) (m+loads live)
    (vectorSite t s j v (factor live a) acc) (fun x => x.recd = vectorRecord t s j v (vs v))
  words : ∀ v < 8, Words (fun z => acc (8*v+z)) (factor live a) (vs v)
  proxy : Soft.Site xs (off+loads live+8) (m+loads live) (fence (.proxy (.sp .shared)) .done)
  before : j = 3 → Soft.Site xs (off+loads live+9) (m+loads live) (fence .tcBefore .done)
  sync : Soft.Site xs (off+loads live+9+extra j) (m+loads live) (bar t (syncPC j) .all .done)
  elect : wp t < 2 → Soft.Site xs (off+loads live+10+extra j) (m+loads live+1)
    (Tree.elect t (electPC j) .done)
  send : wp t < 2 → elected t → Soft.Site xs (off+loads live+11+extra j) (m+loads live+2)
    (oStore k t.1 r s (Output.strip (wp t) j) .done)

theorem Batch.frame (b : Batch t r s j a m 0 live xs acc vs) (pre post : List Tree.Item)
    (ho : off = pre.length) :
    Batch t r s j a m off live (pre ++ (xs ++ post)) acc vs := by
  exact ⟨fun h => ((b.load h).append post).after pre (by omega),
    fun h => ((b.ready h).append post).after pre (by omega),b.zero,
    fun v h => ((b.write v h).append post).after pre (by omega), b.words,
    (b.proxy.append post).after pre (by omega),
    fun h => ((b.before h).append post).after pre (by omega),
    (b.sync.append post).after pre (by omega),
    fun h => ((b.elect h).append post).after pre (by omega),
    fun h e => ((b.send h e).append post).after pre (by omega)⟩

structure Sites (t : Thread k) (r i a m : Nat) (live : Bool) (xs : List Tree.Item)
    (acc vs : Nat → Nat → Nat) : Prop where
  wait : Soft.Site xs 0 m (Tree.wait t.1 (229464+8*(i%3)) (i/3+1) .done)
  proxy : Soft.Site xs 1 m (fence (.proxy (.sp .shared)) .done)
  after : Soft.Site xs 2 m (fence .tcAfter .done)
  batches : ∀ j < 4, Batch t r (i%3) j a (m+j*meetings t live) (3+j*period t live)
    live xs (acc j) (vs j)
  commit : Soft.Site xs (4+4*period t live) (m+meets t live) (oCommit .done)

end Lachesis.SparseAttention.Output
