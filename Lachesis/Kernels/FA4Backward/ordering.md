# Who can reuse a tile

The main kernel costs 2.3 to 2.6% over shipped in the two shapes tested ([host.md](host.md#which-build)). Bare PTX line numbers are in [kernel.ptx](kernel.ptx). A B prefix identifies the original sm_103a PTX before [edits.patch](edits.patch). F is `flash_attn/cute/flash_bwd_sm100.py` at a05e38220c1c and S is PTX ISA 9.4. The schedule below is for the edited text. B1616 and B1968 use k = 2 and bit 15 of 136414352 is set. At 82410bac38 `Mma.ok` admits the paired transpose at M=128 (S:42958–73, D229, [Descriptor.lean](Descriptor.lean)). The [proof](Main/Verified.lean) uses the model’s descriptor and lane mappings.

## The participants

Fix one two-block cluster. Each block has sixteen warps (F400–417). Warps 0–3 reduce dQ, 4–11 compute P and dS then reduce dV and dK, 12 manages Tensor Memory and either issues multiplies on rank 0 for both or reports fills on rank 1, 13 loads, 14 relays the neighbour's dS and 15 is idle. For query and key lengths M and N, cluster x starts at packed tile `max(0, trunc((M+256x−N)/32))`, ending before `ceil(M/32)` (B348–370,404–427,2133–2157,3654–3677, and the equivalent calculation in warp 12). Write t for the difference. Since 256x < N, the start is strictly below M/32 for positive M divisible by 32. Thus t is positive, even on the last key tile. A tile covers 32 positions × four query heads. Use local numbers 0 through t−1.

The whole cluster meets once after initialization (edited 135–169). Every object below is a separate aligned eight-byte word, identified by its byte offset in a block. Exactly one lane initializes it. The initializing thread executes `fence.mbarrier_init.release.cluster` before the relaxed cluster arrival. The acquiring cluster wait publishes these initializations, precisely the class the restricted fence covers (S:27046–54,27182–27200, D-INIT for a later asynchronous signal). No role branches off before the last wait and none reuses an object's bytes. B116–119 originally had *all* lanes of warp 4 initialize the same three words (F1680–83). The walk on the shipped text reaches “mbarrier.init over an object” at B116. PTX requires invalidation before reuse (S:28869–76), and an object's state is outside D-SAME. One elected lane of warp 0 now initializes all 26 words. Offset 336 returns the dQ read.

The last four warps decrease to 104 registers together at 172 before dispatch. As shipped they execute different instructions at B994,403,347,344 (F2051,2074,2092,2150), the last asking for 24. S:46453–57 requires one site per warpgroup. Even equal requests at different sites fail `litmus/collectives/setmaxnreg-warpgroup-role-local-sites-same-count.litmus`. The other groups increase to 136 at 2126,3649. No group changes twice. The arithmetic at 128 registers per thread is exact, 4 × 104 + 12 × 136 = 16 × 128. The decrease needs no increase to run. D-SMR leaves the actual initial register count and pool to the compiler and device.

All elections and shuffles use the full warp. A fixed mask elects the same member (S:28678–92), essential for a commit to track the MMA train of its own issuing lane and for each bulk group to follow the previous one. Barrier 5 counts 13 warps (416 threads) twice. Warp 12 of each block takes part in allocating 512 columns, B996. Both grants cover all 128 rows at base zero. The first barrier 5 (B997,2116,3645) publishes each block's base at byte 288 and its grant before use. Only warp 12 reads the base. The remaining named CTA barriers are 3 for all eight compute warps, 4 for all four dQ warps and 1 and 2 for the two four-warp halves of compute. Use `barrier` in these split paths since `bar` implies CTA-wide alignment (S:26734–37,26755–57, D-APART). The wait loops use ordinary guarded branches because different lanes can finish on different attempts (S:29880–29914, D-UNI). The timeout is a retry hint.

## Shared bytes and their owners

Ranges exclude the right endpoint. W13 loads into its own block and counts the bytes at home. Tensor full words count one local expect on rank 1 and two arrivals on rank 0, the local expect and a vote from rank 1 W12. Statistics stay local. Each tensor return is a multicast commit by the same issuing lane, mask 3. Remote handoffs use cluster scope. Naming the address space `shared::cluster` alone leaves scope at CTA (S:7099–7108,29488–99,29944–54).

| Shared bytes per block | Contents | Full word and local bytes | Reader and return |
|---|---|---|---|
| 1024–17408 | Q | 0, 16384 | S, 8 |
| 17408–50176 | K | also 0, 32768 more on tile 0 | every S, then dK staging |
| 50176–82944 | V | also 16, 32768 more on tile 0 | every dP, then dV staging |
| 82944–99328 and 115712–132096 | dO in two views | 16, 32768 | dV and dP, 24 after both |
| 99328–115712 | Qt | 304, 16384 | dK, 312 |
| 148480–181248 | Kt | 320, 32768 once | all dQ |
| 214016–214528 and 214528–215040 | LSE and row dot | 32 and 48, each 512 | compute, 40 and 56 |
| 132096–148480 and 181248–214016 | outgoing and assembled dS | 344 then 352 | dQ, 336 then 104 |
| 215040–231424 | four dQ stages | barrier 4 | bulk reductions |

Every full phase requires both the ordinary arrivals and the specified byte count. The largest count is 65536, within the signed transaction range even when the completions precede the expect (S:28813–46). Swizzles permute 16-byte atoms within aligned 1024-byte regions. PTX specifies zero fill outside the tensor (S:4520–27). In the model, `Tmap.bytes` keeps those positions with no global source (Model/Tmap.lean:122–135). Completion credits the length of the entire list, including the zero fills (Model/Step.lean:1028–39). The two 512-byte statistic copies require every input byte to exist.

The odd issuer waits at home, then its elected lane reports to rank 0. Five of its seven report sites carry restricted releases (S:7157–65,27046–54). They publish the local tensor writes to the paired reader. The Kt vote at 2029 and the steady Qt vote at 2048 count without such a release. A later release by that same lane carries the bytes. For steady Qt and initial Kt on a multitile call use 2062 through +0 to 1227 before the relevant dK and dQ. For the final Qt, including a single-tile call's Qt and Kt, use 2094 through +304 to 1705. The proof keeps the payload path separate from the counts. The TMA writes and paired reads access the same async proxy in the block owning each byte (D-PLACE, S:7349–51).

For reuse the local loader checks **both** the read return and the preceding full phase. Commit reports the MMA operand reads (S:45128–48, D-CR). Completion at the full word reports the previous bulk writes (S:7240–44). Thus the next write follows both. Before the first generic dV or dK spill, +328 reports the loader's final Q and dO checks, including the earlier K and V fills through the intervening tests. Commit +112 covers every earlier S and dP read by the same issuing lane. The waiters cross proxies at 3500 after hearing +112 and +328. Both slabs are protected. They still wait for +120 before taking dK from Tensor Memory.

For each statistic the eight warps wait on the local full word. Each four-warp group reads 128 bytes at offset 0 or 128 and again 256 bytes later. Bulk completion provides the incoming proxy crossing (S:20837–44). After the reads, barrier 3 joins the warps and lane zero of each signals +40 or +56. The loader waits for eight arrivals and crosses proxies at 660 or 741 before a refill. It drains all five final empty phases at 833–73.

## Tensor Memory and the two paths for dS

F431–474 gives the column assignments. The 256-by-128 paired products give each block 128 rows. For a warp the high address bits select rows `32 × (warp mod 4)` through the next 31. Two compute groups share the rows with distinct columns. Each loads 32 columns starting at 0 or 32 and again 64 later, then stores 16 packed columns starting at 0 or 16 and again 32 later. For dP, add 256 to each address. The read of a loaded register in a move before a wait is valid by the true dependency rule (S:41400–05). A register dependency gives no memory handoff.

| Columns | Sequence of users | Evidence of completion |
|---|---|---|
| 0–63 | S, then packed P, then dV's A operand, then the next S | 64 then 72, then same-lane MMA pipeline |
| 64–127 | S, then dQ for the preceding tile if any, then later S or the last dQ | 64 then 96, then 144 and 152 |
| 128–255 | dV accumulates across query tiles, then compute reads it | 112 once |
| 256–383 | dP, packed dS in the first 64, dK's A operand, next dP | 80 then 88, then same-lane MMA pipeline |
| 384–511 | dK accumulates across query tiles, then compute reads it | 120 once |

Every product starts with the accumulator disabled at its first instruction unless extending an existing dV or dK. See B1059,1164,1246, the predicate derived from %r1741 at B1469,1882 for dK, and B1607,1959 for dQ. The eight dQ mask words are zero. Accumulator reads and writes of the same shape and address, and an A read before any later D write, are pipelined for the one issuer (S:41163–81, D-C4). The only shape change in a D overlap here is between S and dQ. That change needs the explicit handoffs.

Warp 12 commits S to 64 and dP to 80, one credit in each block. Every compute warp waits on both in order (B2232,2972). A `tcgen05.fence::after_thread_sync` orders each group of tensor accesses after the relevant waits. A completion wait and `tcgen05.fence::before_thread_sync` order lane accesses before publication (S:41255–65,41343–95, D-ORD). Within a block, barrier 3 at 2774 and 3018 separates a read from stores that could overwrite another warp's columns. The one at 3171 guards nothing. The second dP load reads 320–383, which no store before the next dP touches. After P's stores, 2946–48 joins the lanes at barrier 3. After dS's stores, edited line 3381 joins the lanes of each warp. Each elected lane relays the group's Tensor Memory operations with the after/before pair and one relaxed cluster arrival, 16 in all on the leader's 72 or 88, respectively. These `TcSync` paths carry Tensor Memory accesses only. The leader waits for P before issuing dV, for dS before dK. B1022,1126 are the initial empty checks.

For tile j the leader waits on 96 before writing dQ. These 16 arrivals on rank 0 come **after the compute warps have read S of tile j+1** (B2272–82, F4443–48), or after staging the final dS when there is no next S (B3444–51, F4756–60). On the repeated path, load wait 2286 and before-fence 2287 precede warp synchronization 2288 and the after/before pair at 2289–90. Relaxed arrival 2296 carries Tensor Memory ordering. Publication of the ordinary shared stores goes through +344 below. The same split applies to the final credit at 3464.

The dQ product uses 128 rows split over the pair. Local row r below 64 and output column n occupy lane `r+64⌊n/64⌋`, column `64+n mod 64` (`Mma.dAt`, S:42966–73). Commit +144 tells the four reducing warps per block to take all 64 columns by two loads each. After the load wait, before-fence and warp sync, each elected lane uses an after/before fence pair and a relaxed cluster arrival on +152 (3755–65). These eight credits to rank 0 report the Tensor Memory reads. It waits before writing the next S and before the tail dQ. Even the final two dQ writes with no intervening S are separated. The final +152 is consumed at 1951.

The same dS values also travel through shared memory (B3122–3451, F4660–4760). At each stage the low seven thread bits give a row and bit 7 chooses a 64-byte half-row. Four 16-byte stores per thread cover one 16384-byte half after XOR of bits 4–6 with bits 7–9, an involution. Block c keeps stage c in half c of the 32768 bytes at 181248 and places stage 1−c at 132096. B3157–72 copied uninitialized second-stage registers on rank 0 after storing stage zero. The edit deletes these dead reads for D82. Rank 1 still needs the reverse moves at B3354–69 to send its first stage.

After barrier 3 at 3418, thread 256 crosses proxies (3433), releases locally to +344, arms the peer's +344 with an explicit relaxed cluster arrive-expect, then copies to the peer (3434–44, S:29489–29501). The other rank does the same. The receiver needs both arrivals and 16,384 completed bytes. It cannot infer their order from the phase change. The receiving block's W14 acquires all three at 216. Its elected lane publishes accesses to its own shared bytes by restricted release 226 and relaxed cluster arrival 227 to the even +352. Two such votes precede the issuer's acquire at 1481 or 1796. The local generic stores have crossed at 3433. The received write and dQ read are both async at the receiving block under D-PLACE.

Two different accesses must end before reuse. For the assembled operand, dQ reads precede commit +336, acquired at 239. The elected W14 lane executes a proxy fence then releases to local +104 at 248–49. For the outbound buffer, the sender's copy read precedes completion on peer +344. The peer's W14 acquires that completion and returns a credit to the sender’s +104 by full release 233. Each compute thread acquires both credits at 3298 and crosses proxies at 3303 before generic overwrite, including reuse of the sent half (S:27089–96). The next copy into the opposite rank follows both votes too, through that rank's credit at 233 and the local +336 path through dQ. No next use exists on the final tile, so neither +104 credit is sent. The final +336 wait remains.

**Why the wait on +104 stands after both tensor stores.** The credit protects shared bytes, the outgoing half and the assembled operand. The first use of either in a turn is the store of the kept half, at 3329–32 on rank 0 and 3358–61 on rank 1, and the outgoing half follows at 3414–17. The wait at 3298 and the fence at 3303 are the last lines before these that every lane runs. All 256 lanes meet at 3418 before the arm at 3435 and the copy at 3444, so no copy leaves while a lane still waits. What now runs ahead of the wait touches no shared byte that the credit returns:

* The first dS store at 3140 overwrites columns that the first dP load read. That load is waited for at 3016 and met at 3018. The older dK read of these columns ended before the commit on +80.
* The dot bytes read at 3172–79 are refilled only after +56, sent at 3421.
* The second dS store at 3292 writes 288–319, met at 3018 too.

Both stores may still be on their way while a lane waits. They are drained at 3379, before +88. Nor does the wait hold up what it waits for. The credits of turn j−1 need that turn's two copies and its dQ, and dQ needs +96. Compute has sent its part of these by 2296. An earlier text had the wait before the first tensor store, and compute stood still there until the old dQ had read.

**Why the peer answers.** The next store must wait until the copy has finished reading its source (S:20644–47). The copy at 3444 signals the receiving block’s +344 on completion (S:21326–28). As shipped, the dQ commit at B1730 or B2082 returns both buffers through B3122. PTX says that commit tracks the issuing thread’s earlier asynchronous `tcgen05` operations (S:45128–34). It states no direct order from the copy’s read to the next store. One could read that order through the product by transitivity (S:7335–41,41264–65). Under the model’s `AloneBefore` rule the completion carries the product’s own accesses, without carrying everything that preceded them (Model/Model.lean:1007–19). The loader checks its own prior fills for the same reason.

**Why the answer at 233 is a full release.** A release with `.sync_restrict::shared::cta` covers only accesses to objects in `.shared::cta` (S:27046–55). By definition that is the executing block’s shared memory window (S:3279–88, `Restricts` in Model/Model.lean:927–32). The receiver answers for a read of the sender’s buffer. That buffer lies outside the receiver’s window, so the answer needs a full release. This was the costliest edit in the earlier timing tests. The selected text was timed with all its edits together.

## The reductions

For dQ each rank makes eight 4096-byte strips from its half of the product, B3768–3959 (F5170–5195). Lane index within 128 gives a 16-byte vector offset, the other vector is 2048 bytes later. Thus each strip is filled once, without a hole. Every writer crosses the generic-to-async proxy fence before barrier 4. One elected lane of warp 0 issues the reduction and commits it. The read wait leaving three groups outstanding after strip i covers strip i−3 and all older strips (S:23033–50,23078–81,23095–100). Its new proxy fence and second barrier 4 make slot i−3 reusable at i+1, including across loop turns. Warp 0 drains its last reads and all four warps meet again.

For dV and dK the two groups each take two 32-column strips, one at a time. The same vector rule, now with eight offsets 2048 apart, fills 16384 bytes per group, using 16384 × group as the displacement in the old V or K region. Each warpgroup meets at its barrier after the proxy fence, then one elected lane in its first warp issues the reduction. For the first strip it commits and waits for all reads before the return fence and second barrier. For the second strip the slot has no further user, so the final proxy fences at B3542 and B3626 drop out. B3506,3539,3593,3623 originally credited an extra arrival by the issuing warp before joining that same barrier again, a pattern S:26746–49 cautions against. Drop the four extra arrivals and count 128 on every rendezvous, instead of 160 on the returns. The second dV strip and the first dK strip occupy different buffers. The second dV strip may join the next dK commit. The last dK reduction also commits and drains at 3634–35. Global visibility relies on completion of the launch. The source waits leave competing blocks free to update each destination word in any order.

## Every signal and its consumer

This section uses edited lines of [kernel.ptx](kernel.ptx). Each number after + is a byte offset. W denotes a warp. Every multicast comes from rank 0 W12 and sends one arrival to each rank. A tile is numbered 0 through L = t−1. The steady turn j < L forms S and dP for j+1, dK and dQ for j.

| W13 expect and local transfers | Full phase per rank | Rank 1 W12 wait → vote | Rank 0 W12 wait |
|---|---|---|---|
| 318 and 331,344,359,373 | +0 first, K and Q | 1993 → 2002 | 900 |
| 422 and 435,448,461,474,488 | +16 first, V and dO | 2007 → 2016 | 1004 |
| 526 and 539 | +320 Kt | 2021 → 2029 | 1175 |
| 592 and 602 | +304 Qt before L | 2040 → 2048 | 1319 |
| 628 and 638,648 | +0 later Q | 2054 → 2063 | 1227 |
| 701 and 710,719,729 | +16 later dO | 2068 → 2077 | 1395 |
| 790 and 805 | +304 last Qt | 2086 → 2095 | 1705 |
| 390 and 404, then 665 and 676 | +32 LSE | local W4–11 | 2232 on both ranks |
| 505 and 519, then 746 and 757 | +48 dot | local W4–11 | 2981 on both ranks |

| Producer | Object | Consumer |
|---|---|---|
| 140–165, fence 167 | 26 words per rank | all 1024 threads meet at 168–69 |
| 885 paired allocation | handle at +288 and both grants | barrier 5 at 886,2127,3650 then 887 |
| 997,1313 multicast | +8 Q read | W13 610 then 619 for old +0, drain 833 |
| 1164,1685 multicast | +24 dO reads | W13 683 then 692 for old +16, drain 863 |
| 1388,1774 multicast | +312 Qt read | W13 574,772 then 583,781 for old +304, drain 853 |
| 2962,3421 eight lanes per CTA | +40,+56 statistic reads | W13 654,735 and drains 843,873 |
| W13 hears final +0,+16 at 810,818 then 826 | +328 once per CTA | W4–11 at 3495 |
| 991,1307 multicast | +64 S | W4–11 at 2243 |
| 2956 one lane per compute warp | +72 P, 16 arrivals | rank 0 W12 at 1103,1630 |
| 1096,1465 multicast | +80 dP | W4–11 at 2992 |
| 3389 one lane per compute warp | +88 tensor dS, 16 arrivals | rank 0 W12 at 1329,1715 |
| 2296 following next S, or 3464 in tail | +96 S read, 16 arrivals | rank 0 W12 at 1471,1786 |
| after 3418, thread 256 at 3434 plus peer 3435,3444 | +344 assembled dS, two arrivals and 16384 bytes | W14 at 216 |
| W14 at 227 | +352, both ranks | rank 0 W12 at 1481,1796 |
| 1620,1945 multicast | +336 dQ operand read | W14 at 239 |
| W14 at 233 to peer, 249 at home | +104 two reuse credits except after L | W4–11 at 3298 |
| 1614,1939 multicast | +144 dQ | W0–3 at 3714 |
| 3765 one lane per reducer warp | +152, eight arrivals | rank 0 W12 at 1237,1806,1951 |
| 1699,1780 multicast | +112 dV and +120 dK once each | W4–11 at 3485,3575 |
| W4–11 at 3644, W0–3 at 3978 | second barrier 5, 416 threads including W12 | W12 at 2099 |
| W12 at 2108 | peer +296, all 32 lanes | W12 at 2113 before 2121 |

Tests for the initial empty phase need no update. W13 starts with 308,380,412,495 and takes its first +312 and +304 tests at 574,583 or 772,781. Rank 0 W12 uses 911,1015 and the first of 1237 or 1806. Compute starts with the +104 test at 3298. With t tiles there are t phases per destination for each repeated counter except +104, which has t−1. The one-shot words are +112,+120,+296,+320,+328. The 16 static multicast sites issue 7t+2 commits in all, one per tile for +8,+24,+64,+80,+144,+312,+336 and one each for +112 and +120.

| Issuing sites | Wait and separation |
|---|---|
| S loads 2250,2267 | 2286 on later turns, 2772 on every turn before 2774 |
| P stores 2776,2945 | 2946 then barrier 3 at 2948 |
| dP loads 2999,3153 | 3016,3170 then barrier 3 at 3018,3171 respectively |
| dS stores 3140,3292 | 3379 then warp sync 3381 |
| dV and dK loads 3501,3538,3582,3612 | 3502,3539,3583,3613 |
| dV and dK reductions 3523,3557,3600,3631 | commits 3526,3603,3634 then waits 3527,3604,3635. The middle pair includes both 3557 and 3600 |
| dQ loads 3721,3738 | 3755 then 3756–59 before 3765 |
| dQ reductions 3791,3815,3839,3863,3887,3911,3934,3957 | each commits three lines later then waits with depth 3. The proxy fences before the next barrier 4 protect the slot. Drains 3973,3976 straddle the last rendezvous at 3975 on barrier 4 |

The two 128-thread groups use separate barrier IDs for the last reductions. The 128 dQ threads use barrier 4. These are the pairs of meetings around each reduction. On the left of each arrow the producer warps make the source available. On the right they rejoin the issuing warp.

| Buffer | First meeting → second meeting | Proxy fence after the source-read wait |
|---|---|---|
| V | 3516 → 3537, 3549 → 3563 | 3536 before reusing V. The second strip has no successor |
| K | 3593 → 3611, 3623 → 3639 | 3610 before reusing K. The second strip has no successor |
| dQ, strips 0–3 | 3782 → 3799, 3807 → 3823, 3831 → 3847, 3855 → 3871 | 3796,3820,3844,3868 |
| dQ, strips 4–7 | 3879 → 3895, 3903 → 3918, 3926 → 3941, 3949 → 3964 | 3892,3916,3939,3962 |

## Why no role has to go first twice

1. Both loaders supply the initial Q with K, LSE, both dO views with V, dot, Kt and the first Qt without a prior read return. Rank 1 W12 can report Q, dO and Kt. Rank 0 can issue S, then dP, waiting on empty phases for P and dS. Compute can supply P, then tensor dS and the two shared halves. W14 can report both halves. The issuer can take P and finish the first dV update.
2. In turn j < L, the preceding S and dV return Q and dO. The two local statistic returns occur in compute. W13 can issue Qt of j, Q and dO of j+1, with their statistics. Rank 1 reports Qt, Q and dO in that order. Rank 0 can take Q, wait for the earlier dQ loads if any, issue the next S, use Qt and tensor dS for dK, then form the next dP. Compute reads that S and posts +96 before it needs +104. The issuer can now take +96 and +352 and produce dQ and +336. W14 releases the local credit and the reducer warps take dQ. The next compute stores and next dV can proceed. W13 needs Qt's read return only for the next Qt.
3. With no next S, compute sends +96 directly after the final exchange. W13 gives +328 after its last Qt and final Q and dO polls, before waiting for Qt's return. W12 reports +112, takes the last Qt and tensor dS, reports +312 and +120, then takes +96, +352 and the previous +152 if any. Final dQ supplies +144 and +336. W14 sends no reuse credit on this last turn. W12 takes the last +152. This argument also works with one tile and no steady turn.
4. Each repeated update follows a test of the preceding phase (S:28897–98). [LoadReadReuse](Main/LoadReadReuse.lean) follows the local and remote fill reports. [PulseReuse](Main/PulseReuse.lean) follows +104 through +336 and +96 at home, and through the opposite +344 for the peer credit. The two routes cover the local writer and remote arm separately. The induction considers the prefix reaching the update, without assuming future waits succeed.
5. Each allocation warp relinquishes its permit. Barrier 5 joins the 12 reader warps after their final tensor load waits and before-fences. W12 executes the after/before pair at 2100–01. The full release and acquire on +296 also carry the odd block's reset of the even allocation byte to the even block before exit. After 2119 the pair frees all 512 columns (S:41456–65,41549–57). Every remote update has a wait at the addressed block, directly or through its commit, and the initial cluster meeting precedes all remote accesses (S:1666–69,40984–90). No pair waits for another pair.

All inner trains have fixed lengths. [ForwardProgress.lean](Main/ForwardProgress.lean) rules out a stalled role under D-FAIR. [Main.safe and Main.accounted](Main/Verified.lean) combine the handoffs with descriptor and lane calculations. The model checks safety on prefixes and the gradient values on completion.
