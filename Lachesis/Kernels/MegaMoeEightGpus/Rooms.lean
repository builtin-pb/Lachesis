import Kernels.MegaMoeEightGpus.Heap
import Kernels.MegaMoeEightGpus.RanksTold

/-!
# What one launch shows of memory, part by part

`Rooms W` is all that is asked of a kernel by itself: that every place which only it names is safe, and that its own uses of the bytes of global memory are in order. What launches do to one another is put together from it in `Between…`: a rank's calls follow one another; what the ranks write for each other is told by words (`Ranks…`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

variable {k : Job} {C : Calls}

/-- What is asked of a place that only the launch names. -/
abbrev Safe (W : World k C) (l : Loc) : Prop := W.H.Protected l (k.prog.Complete W.X.all)
/-- Of the bytes from `lo` to `hi` of each block's shared array. -/
def SafeSm (W : World k C) (lo hi : Nat) : Prop := ∀ c o, lo ≤ o → o < hi → Safe W (sm k c o)
/-- Of the bytes from `lo` to `hi` of the rank's own buffer. -/
def NeatBuf (W : World k C) (lo hi : Nat) : Prop := ∀ o, lo ≤ o → o < hi → Neat W (buf k o)

/-- An update of a barrier in shared memory comes after a wait that has shown the phase before it over: what the model's `UnwaitedPhase` asks of each. -/
def Waited (W : World k C) (a : W.E) : Prop := 1 ≤ (W.H.rv a).phase → ∃ w, (∃ x ∈ W.H.acc? w, x.2.query ∧ x.2.answers) ∧ W.H.SameFp w a ∧ (W.H.rv w).phase = (W.H.rv a).phase ∧ W.H.BaseOrBefore w a ∧ ¬∃ s l f, W.H.rf s l w ∧ ¬W.H.Reads f ∧ W.H.co s f ∧ W.H.co f a
/-- What is asked of the barriers' words from `lo` to `hi` of each block: that they are safe, and that each update waits so. -/
def SafeMb (W : World k C) (lo hi : Nat) : Prop := SafeSm W lo hi ∧ ∀ c o a, lo ≤ o → o < hi → W.H.mbUpdate a → W.H.In a (sm k c o) → Waited W a

/-- Offsets of the buffer that ranks other than its owner touch: the barrier's two words; `their results are there`; how many rows each sends; their sum; the lists of rows; the tokens; the results. -/
def Shared (o : Nat) : Prop := 20 ≤ o ∧ o < 28 ∨ 128 ≤ o ∧ o < 192 ∨ 17152 ≤ o ∧ o < 20224 ∨ 33536 ≤ o ∧ o < 33920 ∨ 21140224 ≤ o ∧ o < 47682304 ∨ At.token ≤ o ∧ o < At.sharedInner ∨ 1965103872 ≤ o ∧ o < At.size

/-- Where copy `p` of the result of row `i` stands: byte `b` of its 14,336. Copies 0 to 5 are its experts', copy 6 the shared one's. -/
def resultAt (p i b : Nat) : Nat := 1965103872 + 247726080 * p + 14336 * i + b

/-- `e` comes behind the thread's wait for the writer (line 279), or is started behind it. -/
def PastWait (W : World k C) (e : W.E) : Prop := ∃ w, ∃ t : Thread k, ∃ i j, W.H.ev w = .own t (t, i) j (.asyncWait .grid) ∧ W.H.Later w e
/-- Behind `p`, which has heard another rank: `e` is generic and comes after `p`, or a proxy fence of `e` stands between. -/
def Behind_ (W : World k C) (p e : W.E) : Prop := W.H.proxy e = .generic ∧ W.H.BasePath p e ∨ ∃ g, W.H.BasePath p g ∧ W.H.ProxyFence g g e ∧ W.H.BasePath g e

/-- **What a kernel shows of memory**, place by place, by itself. -/
structure Rooms (W : World k C) : Prop where
  /-- In another rank's buffer it touches only what ranks share, in its own only what lies there. -/
  abroad : ∀ {e q o}, W.Mine e → W.H.IsMemOp e → q < 8 → W.H.In e (bufOf q o) → o < At.size ∧ (q = k.r ∨ Shared o)
  /-- The two meetings of all blocks and the count of calls. -/
  grid : NeatBuf W 0 20
  /-- The counters by which tasks are taken. -/
  taken : NeatBuf W 28 60
  /-- How many rows the blocks have counted for each of the 384 experts. -/
  counts : NeatBuf W 768 3840
  /-- A block of rows' words: how many rows are in the ring; a counter that nobody reads; the slices multiplied; and the slices stored. And the shared expert's slices. -/
  filled : NeatBuf W 37632 40192
  idle : NeatBuf W 4231936 4234496
  halves : NeatBuf W 8426240 8431360
  stored : NeatBuf W 16814848 16817408
  slices : NeatBuf W 21009152 21013472
  /-- Which row is at each place of the ring. -/
  owners : NeatBuf W 155357952 165449472
  /-- The shared expert's numbers between its products, and their scales. -/
  sharedMiddle : NeatBuf W 325393152 391748352
  /-- The ring's rows, their scales and weights; the numbers between the products, and their scales. -/
  pool : NeatBuf W 391748352 1272552192
  poolScales : NeatBuf W 1272552192 1492753152
  poolWeights : NeatBuf W 1492753152 1493244672
  middle : NeatBuf W 1493244672 1870732032
  middleScales : NeatBuf W 1870732032 1965103872
  /-- Nothing else of its buffer is touched but by the ranks' words. -/
  rest : ∀ {e o}, W.Mine e → W.H.IsMemOp e → W.H.In e (buf k o) → Shared o ∨ o < 20 ∨ 28 ≤ o ∧ o < 60 ∨ 768 ≤ o ∧ o < 3840 ∨ 37632 ≤ o ∧ o < 40192 ∨ 4231936 ≤ o ∧ o < 4234496 ∨ 8426240 ≤ o ∧ o < 8431360 ∨ 16814848 ≤ o ∧ o < 16817408 ∨ 21009152 ≤ o ∧ o < 21013472 ∨ 155357952 ≤ o ∧ o < 165449472 ∨ 325393152 ≤ o
  /-- **The tokens** of any rank are only read: its own behind the wait for the writer, a peer's behind that peer's announcement, and before it leaves the call. -/
  tokens : ∀ {e q o}, W.Mine e → W.H.IsMemOp e → q < 8 → At.token ≤ o → o < At.sharedInner → W.H.In e (bufOf q o) → (W.H.Data e ∧ ¬W.H.Writes e) ∧ W.H.proxy e ≠ .tensormap ∧ W.H.proxy e ≠ .texture ∧ (q = k.r ∧ PastWait W e ∨ ∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ Behind_ W p e ∧ ∀ {s d' : Fin 8} {a}, s.val = k.r → W.X.ranks.leave k.j s d' a → W.H.BaseCause e a)
  /-- **The results**: of any rank's, the launch's own uses are in order; -/
  results : ∀ q < 8, ∀ o, 1965103872 ≤ o → o < At.size → Neat W (bufOf q o)
  /-- it stores those of the rows and copies that its own experts have worked on, generic stores all, once it has heard all ranks announce, and before it says so to the owner; -/
  given : ∀ {e} {q : Fin 8} {o}, W.Mine e → W.H.Writes e → 1965103872 ≤ o → W.H.In e (bufOf q o) → W.H.proxy e = .generic ∧ (∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ W.H.BasePath p e) ∧
    (∃ p i b, b < 14336 ∧ o = resultAt p i b ∧ i < k.rows ∧ (p < 6 ∧ C.expert k.j q i p < 384 ∧ C.expert k.j q i p / 48 = k.r ∨ p = 6 ∧ q.val = k.r)) ∧
    ∀ {s : Fin 8}, s.val = k.r → (∀ {a}, W.X.ranks.done k.j s q a → ∃ f, (∃ t r n, W.H.ev f = .own t r n (.fence .aliased)) ∧ W.H.BaseCause e f ∧ W.H.BasePath f a) ∧ ∀ {d a}, W.X.ranks.leave k.j s d a → W.H.BaseCause e a
  /-- and reads only its own, when the rank that stored them has said so (line 5857); and before it leaves the call. -/
  taken_ : ∀ {e q o}, W.Mine e → ¬W.H.Writes e → W.H.IsMemOp e → q < 8 → 1965103872 ≤ o → W.H.In e (bufOf q o) → q = k.r ∧ ∃ p i b, b < 14336 ∧ o = resultAt p i b ∧ i < k.rows ∧
    (p < 6 ∧ C.expert k.j k.r i p < 384 ∧ (∃ (d s : Fin 8) (r : W.E), d.val = k.r ∧ s.val = C.expert k.j k.r i p / 48 ∧ W.X.ranks.fetch k.j d s r ∧ Behind_ W r e) ∨ p = 6)
  /-- The output, and the matrices, which are only read. -/
  output : ∀ b, Neat W (tenOf k .output b)
  matrices : ∀ x : Arr, x ≠ .output → ∀ b, Unwritten W (tenOf k x b)
  /-- A block's shared array: its first part, used twice, the stages of tokens but the last bytes of the sixth among it; those; the stages of weights, and of their scales; the epilogue's largest numbers; the tasks. -/
  front : SafeSm W 0 114688
  stageTokens : SafeSm W 114688 120832
  stageWeights : SafeSm W 120832 219136
  stageScales : SafeSm W 219136 225280
  weightScales : SafeSm W 225280 228352
  largest : SafeSm W 228352 229376
  slots : SafeSm W 229376 229440
  /-- The barriers: of the pulls; of the stages and of Tensor Memory's halves; of the last copies; of the tasks. -/
  pulls : SafeMb W 229440 229472
  stages : SafeMb W 229472 229600
  copies : SafeMb W 229600 229728
  tasks : SafeMb W 229728 229760
  /-- The word that says where Tensor Memory's column is. -/
  column : SafeSm W 229760 229764
  /-- Tensor Memory: its cells, its allocator, and the byte by which a pair hands its column over. -/
  cells : ∀ c < 148, ∀ x < 128, ∀ y < 512, Safe W (k.own (.cell c x y))
  allocator : ∀ c < 148, Safe W (k.own (.alloc c 2))
  hand : ∀ c < 148, Safe W (k.own (.hand c))
  /-- What it only reads of the words between ranks is read by the lines that wait for them (491, 512, 1082, 2721, 2743, 5857; 588, 981; 623), in its own rank's buffer: from `Totals`, since others read where they are told to (623, 687, 705, 716, 5227). -/
  reads : ∀ {e l ω}, W.Mine e → W.H.Reads e → ¬W.H.Writes e → l ∈ Run.words ω → W.H.In e l → ∀ r : Fin 8, r.val = k.r → W.X.ranks.Used k.j r ω e
  readsCounts : ∀ {e l w}, W.Mine e → W.H.Reads e → ¬W.H.Writes e → l ∈ (W.X.letters (Run.counts C)).fp w → W.H.In e l → w.1.val = k.r ∧ (W.X.letters (Run.counts C)).read w k.j e
  readsSlots : ∀ {e l w}, W.Mine e → W.H.Reads e → ¬W.H.Writes e → l ∈ (W.X.letters (Run.slots C)).fp w → W.H.In e l → w.1.val = k.r ∧ (W.X.letters (Run.slots C)).read w k.j e

end Lachesis.MegaMoeEightGpus
