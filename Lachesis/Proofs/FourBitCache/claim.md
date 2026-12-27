# How far can four-bit rounding move one attention output?

**[Four-bit attention guarantee](Claim.lean).** Fix the cache of finite BF16 keys and values, the real query and the dense positions before drawing any offsets. Each code fits four bits. The expected output error has a bound for any such inputs.

**The grid.** For each 128-coordinate row separately store the least finite BF16 step $\Delta$ at least $\max(2\max_j|x_j|/15,2^{-116})$. Store zero for an all-zero row. Use real and integer arithmetic after the stored step. Round $256x/\Delta$ to integer $r$, ties to even (zero for a zero row). For uniform byte $d$ store $c=8+\lfloor(r+d-128)/256\rfloor$ and read $\Delta(c-7-(d+1/2)/256)$. The fine rounding moves each coordinate by at most $\Delta/512$. The 256 errors about that grid are centered.

**The bound.** Let $Y$ be the original output and $Y'$ the decoded output. With only fine rounding on compressed rows, compute $p=\operatorname{softmax}((q\cdot k_i/\sqrt{128})_i)$ and $y=\sum_i p_i v_i$ over all positions. Put $\delta=\|y-Y\|$ and $u_i=\|v_i-y\|$. Below, sum only over compressed positions without renormalizing. With $\nu=(1-256^{-2})/12$, the logit variance about the fine grid is $a_i=\nu\Delta_{Ki}^2\|q\|^2/128$ and the mean squared value error about that grid is $t_i=128\nu\Delta_{Vi}^2$. Write $g(a)=e^{a/2}-1$ and $h(a)=e^{2a}$.

$$ \mathbb E\|Y'-Y\|\le\delta+F\sqrt{ \left(\sum_i p_i g(a_i)u_i\right)^2+ \sum_i p_i^2\left[(h(a_i)-1)u_i^2+h(a_i)t_i\right]}. $$

* `independent` uses fresh bytes across positions, roles and coordinates. Storing them raises the cost from 4.125 to 12.125 bits per number. $F=\exp(\sum_i p_i^2 a_i)$.
* `sharedMasks` uses $1+\lceil\log_2 n\rceil$ independent 128-byte masks per role for $n>0$ positions. XOR the first mask with those selected by the position index bits (2 KiB per role at 32K). Any two distinct positions have independent offsets. Take $F\ge0$ with $F^2=(1+\sum_i p_i g(a_i))^2+\sum_i p_i^2(h(a_i)-e^{a_i})$.

**A simpler reading.** For independent bytes use the largest logit variance $a$, weight concentration $P=\sum p_i^2$ and combined value noise $T=\sum p_i^2t_i$. Let $A$ and $B$ be the sum and sum of squares of the weighted distances $p_i u_i$. Empty sums and maxima count as zero. Then `simple` bounds the same expected error by

$$ \delta+e^{Pa}\sqrt{(g(a)A)^2+(h(a)-1)B+h(a)T}. $$

In our measurements on Qwen3-8B, plain four-bit rounding gave smaller RMS errors than dithering in 1,168 of 1,536 head–prompt pairs. Dither's benefit is the guarantee. With sharp attention the bounds can be useless. Take one compressed token with key step 1 and values all 7.5. Its weight stays 1 and mean error about 3.26. At $\|q\|\approx55.4$ all bounds reach about 178, or 210% of output length.

The guarantee excludes pseudo-random generators, kernels, finite arithmetic after the scale and next-token accuracy. It does not cover a query or cache that depends on these offsets, including tokens generated after a noisy read.
