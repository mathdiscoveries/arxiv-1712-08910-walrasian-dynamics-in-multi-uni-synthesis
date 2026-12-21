# Sharp price-crossing bounds for All-or-Nothing dynamics

## Market and moves

Use the setting of Brânzei and Filos-Ratsikas, [*Walrasian Dynamics in Multi-unit Markets*, §§2, 5, Definition 7 and Open 1](https://arxiv.org/pdf/1712.08910v3#page=18). Let \(n,m\ge1\) be integers. Buyer \(i\) has public budget \(B_i>0\), true unit value \(v_i\ge0\) and bid \(s_i\ge0\), possibly above value. These numbers may be real or restricted to multiples of any common input tick \(\epsilon>0\). The seller has \(m\) identical indivisible units. At each price \(p\in\delta\mathbb Z_{>0}\), with \(\delta>0\), let
\[
 d_i(p)=\min(m,\lfloor B_i/p\rfloor).
\]
A buyer bidding above the price demands exactly \(d_i(p)\), one bidding below demands zero, and one at the price accepts every integer from zero through \(d_i(p)\). The price is envy-free if some selection from these demands totals at most \(m\).

Select the least envy-free price. Fill above-price demands, give below-price buyers zero, then visit tied buyers in increasing index order. Give each its request if it fits, and otherwise zero, continuing after a skip. Use either the literal request \(\lfloor B_i/p\rfloor\) throughout or the capped request \(d_i(p)\) throughout. Utility for \(x_i\) units is \((v_i-p)x_i\) if affordable and \(-\infty\) otherwise.

Consider any path from any bids, changing one bid per step to strictly increase that buyer's true utility. A strict best response also maximizes that utility against the unchanged opponents. For any real \(a\), write \(U(a)\) for the number of steps with old and new prices \(p\le a<q\), and \(D(a)\) for the number with \(q\le a<p\).

## Theorem

Write the distinct true values as \(t_1<\cdots<t_d\), with multiplicities \(n_j\). Set
\[
 P(a)=\prod_{j:t_j>a}(1+n_j),\qquad
 P=\prod_{j=1}^d(1+n_j),\qquad
 K=\min\{k\in\mathbb Z_{>0}:\sum_i d_i(k\delta)\le m\}.
\]
An empty product is one.

1. Simultaneously for all real thresholds,
   \[
   U(a)\le P(a)-1,\qquad D(a)\le P(a).
   \]
   Counting a crossed true value once per buyer having that value, the total downward count \(C=\sum_i D(v_i)\) is at most \(P-1\), and the total upward count \(\sum_i U(v_i)\) is at most \(P-1-n\). For each buyer of value \(t_j\), in the subsequence of its own moves there are at most \(P(t_j)\) maximal runs of bid increases and at most \(P(t_j)\) maximal runs of bid decreases. Total path length is at most \(2K(P-1)\). Every move is a strict best response.

2. For **every** \(d\ge1\), every choice of positive integers \(n_2,\ldots,n_d\) and every integer \(b\ge1\), there is an integer market with unit ticks and
   \[
   n_1=b+3+\sum_{j=2}^d n_j
   \]
   in which one path attains **both** crossing bounds at **every** \(a=t_j\) simultaneously. Both total crossing bounds are attained. Every buyer above the lowest value and at least \(b\) lowest-value buyers attain the bound on runs of decreases. Only two distinct reports are used on the path, and no buyer is tied at the price. The numerical values of the tiers are chosen in the construction.

3. Let \(F(n,d)\) be the maximum of the total downward count \(C\) over all such markets and paths with \(n\) buyers and exactly \(d\) distinct true values, allowing arbitrary supplies and ticks. For fixed \(d\), \(F(n,d)=\Theta_d(n^d)\) as \(n\to\infty\). Uniformly for \(1\le d\le n\), as \(n\to\infty\),
   \[
   \log(1+F(n,d))=\Theta\!\left(d\log(1+n/d)\right)
   \]
   with absolute constants. The lower orders already hold with integer data, unit ticks and two reports along the path.
