---
r2d_id: "addendum-214"
title: "R²D Addendum 214 — What Must Occur Together?"
subtitle: "I could give you any two returns. Why did I refuse the third?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 214
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-26"
promotion_basis: "explicit_author_authorization_2026-12-26"
date: "2026-12-26"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 26, 2026  
**Status:** Author-approved for canon publication

**I have four places to fill. You can choose which return I put in the first place. You can choose which return I put in the second. You can even insist that I put the same return in both. When you ask me for a third copy, I may have to refuse. What changed in the return you asked me to repeat?**

## 214.1. How many heads were attached?

In [Addendum 213, §1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-213-the-form-of-muscle.md) I began with two attached myosin heads. I detached one and attached another. I could read a change in which heads were attached while the number attached remained at two.

Keep just two of the places. At each site I can read attached, $1$, or detached, $0$. Admit all four assignments. If I ask how many heads are attached, I get three answers.

| Number attached | Which places | Ways |
|:---:|:---:|---:|
| 0 | $00$ | 1 |
| 1 | $01,\ 10$ | 2 |
| 2 | $11$ | 1 |

There are twice as many ways to have one head attached as to have both attached. Will I count one attached twice as often as I count both attached?

I can count the ways before either site is occupied. To count occurrences I have to say what the two sites are required to realize together.

## 214.2. What did I count eight times?

For this counting example I require eight changes, one site at a time. Each site changes four times. All four assignments must occur. Read the two sites just before each change. Here is one return, $Q$. After the eighth change I am back at $00$.

| Change | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|:---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| Places | $00$ | $01$ | $11$ | $10$ | $11$ | $01$ | $11$ | $10$ |
| Attached | 0 | 1 | 2 | 1 | 2 | 1 | 2 | 1 |

Each head attached twice and detached twice. I counted neither attached once, one attached four times and both attached three times. The closing $00$ is the first entry again.

**The two heads agreed exactly in the number of attachments and detachments. They gave me three times as many occurrences of both attached as of both detached.**


## 214.3. Why did I refuse the third copy?

I now count complete returns. Each of the four places in my opening offer takes an entire record like $Q$. I require the four records to go together in pairs. Wherever one member of a pair reads attached, the other reads detached. I compare the cycles in the same direction and can choose where to begin the second reading.

Exchange $0$ and $1$ throughout $Q$. I get a row beginning at $11$. Begin two changes farther along so that this row too starts at $00$. Call it $\bar Q$. Its first entry complements the third entry of $Q$.

| Return | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|:---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| $Q$ | $00$ | $01$ | $11$ | $10$ | $11$ | $01$ | $11$ | $10$ |
| $\bar Q$ | $00$ | $01$ | $00$ | $10$ | $00$ | $01$ | $11$ | $10$ |

You chose $Q$ twice. I can complete the four places with two copies of $\bar Q$. If you choose $Q$ three times, I have just one place left. What if I put $\bar Q$ there?

| Four returns | Neither | One | Both |
|:---|---:|---:|---:|
| $Q,Q,\bar Q,\bar Q$ | 8 | 16 | 8 |
| $Q,Q,Q,\bar Q$ | 6 | 16 | 10 |

All four returns in the second row close. Every one of them is permitted in the first row. The third $Q$ needs a partner I have nowhere to put.

I left the choice of partners open. Had I told you beforehand that the first two places were partners, I might have had to refuse your second $Q$.

## 214.4. Which replacement did I make?

In **mathematical recursive replacement**, $01$ and $10$ count as two ways of having one head attached. At the next boundary a whole return takes one place in a pair. I can count the ways to fill that place before either return occurs.

In **physical recursive replacement**, the ones that realize the enclosing One have to occur in a relationship that One can sustain. I can list every possible partner for $Q$ and still leave the physical requirement unfulfilled. A partner must occur.

By *together* I mean in the same realization of the enclosing relationship. I have imposed no simultaneity between the two changes. The pairing is a proposed requirement for this counting example. Establishing it in muscle would require a physical comparison of the returns.


## 214.5. How much of the answer did closure supply?

Keep the eight changes of §214.2, with four reversals of each site and all four assignments present. I mark the starting assignment and require the last change to restore it. I can return to it earlier. The enclosing comparison specifies which complete returns can realize it together.

The eight changes order the readings within one return. I have assigned no duration to an entry. I count eight occurrences at the boundary that reads the two sites and one compatible completion at the boundary that counts returns. This is the distinction made in [Part I, Definitions 26–27](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L3896-L3922) and [Addendum 171, §1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-171-what-counts-as-one-replacement.md).

Write $v_i$ for the occurrences of $i$ attachments in one return.

**Theorem 214.1 (The balance within a return).** Every permitted return gives

$$
(v_0,v_1,v_2)=(2-d,4,2+d),\qquad d\in\{-1,0,1\}.
\qquad (214.1)
$$

**Proof.** From one attachment I can go to neither or both. From either extreme I must go to one. The middle class therefore occupies four of the eight places. The two extremes share the other four. Each must occur at least once. Set $d=v_2-2$. $\square$

I already have $d=1$ in $Q$ and $d=-1$ in $\bar Q$. To get $d=0$ go around $00,01,11,10$ twice. Call this return $P$. All three returns contain every assignment. I can start any one of them at any required assignment.

## 214.6. How many different returns have I admitted?

Choose the four changes of the left site. The remaining four change the right site. The starting assignment and the four choices determine the row. Both sites return. The finite enumeration in the accompanying proofs gives the following count. Of the $\binom84=70$ choices at each start, twelve leave out an assignment.

| Marked start | $d=-1$ | $d=0$ | $d=1$ | All |
|:---:|---:|---:|---:|---:|
| $00$ | 24 | 26 | 8 | 58 |
| $01$ | 16 | 26 | 16 | 58 |
| $10$ | 16 | 26 | 16 | 58 |
| $11$ | 8 | 26 | 24 | 58 |
| **All** | **64** | **104** | **64** | **232** |

I counted distinct ordered rows. Moving the beginning counts a different row only if it changes the ordered entries. Counting each row once gives $(464,928,464)$. I have recovered $1:2:1$ in the catalogue of possibilities.


## 214.7. What if I require every possibility to occur?

Give me two rows of 232 places each. One place now holds one complete marked return. Put the entire catalogue in the first row, once apiece, in a fixed order. In the second row require each return to begin and end at exactly the assignment marked above it.

I have made the first row a physical requirement of this example. Every possibility in the catalogue has to occur at least once. The second row lets me ask what follows after I have met that requirement.

Read the 464 marks in order. Each of $00,01,10,11$ occurs 116 times. Counting the attached sites at those marks gives

$$
(116,232,116).
\qquad (214.2)
$$

I can give you the whole ordered record of marks before you tell me a single one of the paths in the second row. You can check every mark and still have to ask how often both sites were attached **within** the returns.

## 214.8. How many answers can one record give me?

First let the choice at each place in the second row be independent of the other choices. Here independence means that every combination is admitted. I have assigned no probabilities.

**Theorem 214.2 (The 465 counts).** The complete list of possible occurrence counts in the two rows is

$$
(\nu_0,\nu_1,\nu_2)=(928-D,1856,928+D),
\qquad (214.3)
$$

where $D$ is any integer from $-232$ through $232$.

**Proof.** Sum (214.1) over the second row and add the first. The sum $D$ of the second row's $d$ values lies in the stated interval. For $D>0$ put $Q$ in $D$ places and $P$ in the rest. For $D<0$ put $\bar Q$ in $|D|$ places and $P$ in the rest. Use $P$ throughout for zero. Start each return at the required mark. Distinct sums give distinct counts of both attached. $\square$

| Second row, with beginnings adjusted | Neither | One | Both | Ratio |
|:---|---:|---:|---:|:---:|
| All $\bar Q$ | 1,160 | 1,856 | 696 | $5:8:3$ |
| All $P$ | 928 | 1,856 | 928 | $1:2:1$ |
| All $Q$ | 696 | 1,856 | 1,160 | $3:8:5$ |

**All 465 answers give me the same ordered list of 464 marked beginnings and ends.**


## 214.9. Can I determine all four counts without specifying one partner?

Keep the first row. Keep every marked beginning in the second. Now require the 232 returns in the second row to admit a division into 116 disjoint complementary pairs. Every place has one partner. I give you no list of partners. The whole assignment must permit at least one such division.

I can check a proposed pair by reversing the two binary readings at every entry of one return and shifting the beginning around the cycle. I preserve the order of the changes. I require agreement at all eight entries with the other return.

**Theorem 214.3 (What the pair realizes).** The pair requirement leaves exactly one of the 465 triples. Moreover, each of the four joint assignments occurs 928 times in the two rows.

**Proof.** In one member of a pair, $00$ and $11$ together occur four times. Complementation exchanges them. Across the pair I therefore have four occurrences of $00$ and four of $11$. Apply the same argument to $01$ and $10$. Moving the beginning preserves these counts.

The second row gives $116\cdot4=464$ of each assignment. The first gives 464 of each, since complementing the entire catalogue permutes its members. At any two marks I can begin a return at the first and its complement at the second. I obtain

$$
(928,\ 928+928,\ 928)=(928,1856,928).
\qquad (214.4)
$$

This is the only possible triple. $\square$

The enclosing requirement specifies which returns can go together. I gave no instructions about the proportions of the three classes.

## 214.10. Can I recover the pairing from the proportion?

Use the following return $R$ everywhere in the second row, moving its beginning as required.

$$
00\quad01\quad00\quad01\quad11\quad01\quad11\quad10
\qquad (214.5)
$$

I still count $(2,4,2)$ in each return. But I have three occurrences of $01$ and one of $10$. Look at the total in the two rows.

| Requirement | $00$ | $01$ | $10$ | $11$ |
|:---|---:|---:|---:|---:|
| Complementary pairs | 928 | 928 | 928 | 928 |
| $R$ throughout the second row | 928 | 1,160 | 696 | 928 |

Both give (214.4). The unequal middle entries in the last row preclude a complementary pairing. **I can recover the proportion exactly and still be wrong about what had to occur together.**


## 214.11. How much can I uncover?

This time I let you uncover entire returns. Pick any places in the second row. At each place specify any permitted return with the required beginning. Ask whether I can fill the remaining places. You can inspect all eight entries in every return you choose. The identities of the partners are left open.

**Theorem 214.4 (Half the places).** Give $2m$ places any prescribed beginnings. Select any $r$ of them, $0\le r\le 2m$. The separate and paired requirements admit exactly the same choices on those places if and only if $r\leq m$.

**Proof.** If $r\leq m$, give each of the $r$ specified returns a different vacant place for its complement. Every complement contains the required beginning. There remain $2m-2r$ places. Pair them in any order and fill each pair. The specified returns stay where you put them.

If $r>m$, put $Q$ at each selected place, beginning at its prescribed mark. Each contributes $+1$ to the sum of the $d$ values. The remaining $2m-r$ places can contribute at most $2m-r$ in the opposite direction. Hence

$$
D\ \geq\ r-(2m-r)=2(r-m)>0.
\qquad (214.6)
$$

Each complementary pair contributes zero. This selection is admitted under separate replacement and has no paired completion. $\square$

I can now answer the question I began with. Four places leave me free to offer you any two. In the second row of §214.7 I can offer you any 116.

## 214.12. Could a different requirement let me offer you 117?

Give me 117 copies of $Q$ at any 117 places. Give me complete freedom at the remaining 115. Even if I put $\bar Q$ in every one, I am left with

$$
D=117-115=2.
\qquad (214.7)
$$

**Corollary 214.1 (The largest possible offer).** Every requirement that forces the exact proportion in (214.3) must exclude some choices at 117 places. Complementary pairing attains the largest possible number of places at which every choice can remain available.

**Proof.** Exact proportionality requires $D=0$. Inequality (214.6) holds for every completion of the proposed 117 returns. Theorem 214.4 supplies the construction at 116. $\square$

Some choices of 117 returns still go together. What first differs at 117 is the list of possible choices. The theorem concerns that list. A count of how many completions each choice admits would be a different reading.


## 214.13. Would I get the proportion by counting longer?

[Postulate 1 of Part I](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4916-L4964) concerns a fixed realization relation and a sufficiently resolved domain. It relates occurrence counts $\nu_i$ to native multiplicities $W_i$.

$$
\frac{\nu_k}{\nu_i}\ \approx\ \frac{W_k}{W_i}.
\qquad (214.8)
$$

The corollary concerns exact agreement. I would be asking too much of (214.8) if I used the difference of two in (214.7) to decide it.

Return instead to the last line of the table in §214.8. Suppose the enclosure admits any positive number $n$ of complete copies of that two-row comparison. I have now realized every marked return at least $n$ times. The number of occurrences grows to $3712n$. Compare one attached with neither attached.

$$
\frac{\nu_1}{\nu_0}
=\frac{1856n}{696n}=\frac83,\qquad
\frac{W_1}{W_0}=2.
\qquad (214.9)
$$

The logarithmic difference remains $\ln(4/3)$. The [finite-return criterion](https://github.com/r2dscience/r2d-lean/blob/main/PartI/Completion.md) explains why the permission to repeat the complete comparison matters. I supplied that permission here. A return of the two sites alone gives me no such permission.

An increasing count and the realization of every alternative can therefore leave the same discrepancy. Under the paired requirement each complete comparison gives the exact proportion. Both results follow before I assign a clock to a change.

## 214.14. What did I require of a physical realization?

In [Addendum 207, §1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-207-occupancy-before-observation.md) I gave two catalogues of orbital possibilities. A comparison of any two bodies left open which three went together. Here I can give you the complete catalogue, realize every entry in it and tell you which assignment begins and ends every return. You can even specify half of the second row in full. The requirement that determines the proportion can still be absent from every list of choices you have examined.

For this example I can state exactly what must cancel. In the second row, each return giving $(1,4,3)$ contributes one more occurrence of both attached than $P$ does. Each giving $(3,4,1)$ contributes one less. The two numbers of returns must agree for exact proportionality. Requiring complementary partners supplies a reason for that agreement. The return $R$ shows why the agreement cannot supply the reason.

**Proportional realization remains a physical postulate in Part I. For a particular One it can be a theorem of what that One requires to occur together.**


## 214.15. What would I have to measure in muscle?

Suppose I make one complete two-row comparison of §214.7. I count one head attached 1,856 times. I put a mark on the left site. How often was it the one that was attached?

If the proposed pairs occurred, I must get 928. With $R$ I get 696. Put the mark on the right site instead and I get 1,160. I could have followed every change in the number attached without once making the comparison that distinguishes those answers.

Suppose I get 928 for **each** of the four assignments. Have I gone far enough? Use this return $S$ throughout the second row, adjusting the beginning to each mark.

$$
00\quad01\quad11\quad10\quad11\quad01\quad00\quad10
\qquad (214.10)
$$

Each assignment occurs twice. Can any two copies be partners? Begin the complement at $00$. Its first three entries must be $00,01,00$ or $00,10,11$. Neither agrees with $00,01,11$ at the beginning of $S$. Moving the beginning of either cycle cannot make the two cycles complementary.

I would have to keep the eight readings of each return together. I could then ask whether all 232 returns in the second row admit a division into disjoint complementary pairs. Using one partner twice would leave another return unaccounted for.

That test requires a preparation in which I can identify the sites, the elementary changes and what completes one return. I have yet to establish that muscle supplies this particular pairing.

## 214.16. What changed when I asked for the third copy?

Nothing changed in $Q$. Each head could still attach and detach twice. I could still return both sites to $00$. I had already admitted two copies.

I had already committed the two remaining places to the partners of the first two copies.

In [Addendum 213, §18](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-213-the-form-of-muscle.md) I changed the pairing of the sites and kept every multiplicity in the table. Here I kept every individual return available and changed which returns could realize the same One.

**I could count two ways to have one head attached before either site was occupied. To explain why I had to count one attached twice as often as both attached, I had to say what the heads were required to realize together.**

### Formal verification

Lean checks the marked returns, the 465 triples, the four joint counts under pairing, both converse examples, the sharp bound for arbitrary selections and the repeated comparison. An independent enumeration starts with all $4^8$ ordered state records. The physical identification of a compatible return and the proposed pairing in muscle remain separate from these counting results.

