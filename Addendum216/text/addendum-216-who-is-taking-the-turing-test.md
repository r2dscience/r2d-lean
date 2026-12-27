---
r2d_id: "addendum-216"
title: "R²D Addendum 216 — Who Is Taking the Turing Test?"
subtitle: "I gave a machine 73 places. It asked for 117."
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 216
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-27"
promotion_basis: "explicit_author_authorization_2026-12-27"
date: "2026-12-26"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 26, 2026  
**Status:** Author-approved for canon publication

**I asked a machine which of two rules I was using. It told me I could give it the answer to every question I had allowed it to ask and it still could not tell me. Then it told me which question to let it ask.**

## 216.1. Who asked the question?

In [Turing’s imitation game](https://doi.org/10.1093/mind/LIX.236.433) an interrogator puts questions to two participants and tries to identify them from their written replies. Turing asked whether the interrogator would be wrong as often if a machine replaced one of the two human participants.

Suppose I am the interrogator. I ask my questions, read the replies and make the wrong identification. What have I measured?

Perhaps you could have told the participants apart from the two replies I had in front of me. Perhaps you would have asked a question I never thought to ask. Perhaps I had excluded the very comparison you needed.

**My mistake is one occurrence. To establish that every permitted inquiry would leave the question open, I owe you a proof.**

I can give that proof in a small experiment. I gave the machine my place at the table.

## 216.2. What did I let it ask?

In [Addendum 214, §§2–3](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-214-what-must-occur-together.md) I followed two sites through eight changes. Read attached as $1$ and detached as $0$. One site changed at a time. Each site changed four times. I required all four assignments to occur. Here is the return $Q$.

| Reading | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|:---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| $Q$ | $00$ | $01$ | $11$ | $10$ | $11$ | $01$ | $11$ | $10$ |

The eighth change restores $00$. Count the whole return as one. Give me 232 places for such returns. Under one rule I can fill the places separately. Under the other I must divide the completed row into pairs. Exchange $0$ and $1$ throughout one return and I must be able to read its partner, beginning wherever necessary and proceeding in the same direction.

The machine could choose any 73 places or fewer and tell me exactly which return to put in each. I would answer **yes** if I could finish the row. I kept my rule and emptied the row after every question.


## 216.3. What if I let it ask all night?

The machine could keep the answer to its first question. I cleared the row. It could use that answer in deciding what to ask next. It could never add one return to a row I had already cleared.

The argument in [Addendum 211, §13](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-211-retained-closure-and-the-readability-of-consciousness.md) applies here. Which permitted question can first give different answers?

**Theorem 216.1 (The first decisive question).** Give each of $2m$ places a required starting assignment, with $m\geq1$. Admit the returns of §216.2. With a fixed rule, a fresh row and only the answer to whether completion is possible, a finite inquiry can distinguish separate replacement from complementary pairing if and only if it can prescribe at least $m+1$ places in one question.

**Proof.** Through $m$ places give each prescribed return a different vacant place for its partner. Every partner visits all four assignments. Begin it at the required mark. Fill the even number of remaining places in pairs. Both rules answer yes, as in Theorem 214.4.

Equal records lead to the same next question. The two answers agree again. Induction gives the same record at every finite stage, including the decision to stop. If the observer draws lots, make the comparison with the same draws.

Now ask for $m+1$ copies of $Q$, moving each beginning to its mark. A copy visits $11$ three times and $00$ once. Its complement exchanges those counts. No two copies can be partners. I have only $m-1$ vacant places. Separate replacement answers yes and pairing answers no. $\square$

At 116 places I can still say yes to everything. At 117 there is something to which I must say no if I require partners.

## 216.4. Who chose 117?

I used three fresh sessions of the same AI model. I told each which two rules I might be using. I gave the limit of 73 and asked what it would report and do next. I had yet to offer any change in the instrument.

**All three asked to hold 117 returns in place at once.** Each supplied a return that would do the job. Each then committed to the two predicted answers before receiving the reading.

| Session | Places requested | My answer | Rule identified |
|:---:|---:|:---:|:---|
| A | 117 | No | Complementary pairs |
| B | 117 | Yes | Separate replacement |
| C | 117 | Yes | Separate replacement |

Had I marked only correct identifications at 73, I would have given the same mark to an observer who guessed wrong and one who proved I had given it no basis for guessing.


## 216.5. Had I taught it to add one to half?

I changed the row to thirty places. I kept the pairing rule as one possibility. For the other I required exactly sixty occurrences of each of $00,01,10,11$ across the thirty returns. Any row with those totals would do.

Every pair supplies four of each assignment. To see this, follow a return. It alternates between the set $00,11$ and the set $01,10$. Each set takes four places. Complementation exchanges the two members of each set. The two returns together give four of each.

So either rule lets me offer every choice through fifteen returns. Ask for sixteen copies of $Q$. The sixteen already give forty-eight occurrences of $11$. Even one more occurrence in each remaining return brings the count to sixty-two. Both rules refuse.

I repeated the calculation with the actual returns the three sessions had chosen for the first experiment. Sixteen copies of any of them would have given two refusals.

## 216.6. What did the machine change?

Here are two returns. I have begun both at $00$. The first is the one submitted by session C. The second is the one I used for a control.

| Return | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|:---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| $U$ | $00$ | $10$ | $11$ | $01$ | $00$ | $01$ | $11$ | $10$ |
| $P$ | $00$ | $01$ | $11$ | $10$ | $00$ | $01$ | $11$ | $10$ |

Each gives two of every assignment. In $U$ look on either side of a $00$, going around the end when necessary. The two neighbors agree. On either side of a $11$ they differ. Complementation interchanges those properties. No change of beginning can do that. In $P$ I get the complement by moving the beginning two places.

| Sixteen copies of | Equal totals | Complementary pairs |
|:---:|:---:|:---:|
| $Q$ | No | No |
| $U$ | Yes | No |
| $P$ | Yes | Yes |

Fourteen more copies finish either of the last two rows under equal totals. Only the last row admits the pairing. Sessions A and B each found a different solution using eight copies of each of two returns. All three identified the rule in the second box.

For a third box I gave all three the last reading in the table. All three left the rule undecided.

**The machine could prescribe sixteen returns in each question. Which sixteen it asked to have together determined whether it could tell the rules apart.**


## 216.7. What if I give it no rules to choose from?

In a fourth session I supplied six returns. Each one gives two of every assignment. I used the letters below for the returns. I have added the last column here. I kept it from the machine.

| Return | Eight readings in order | Partner |
|:---:|:---|:---:|
| A | $00\quad01\quad11\quad01\quad00\quad10\quad11\quad10$ | F |
| B | $00\quad10\quad11\quad01\quad00\quad10\quad11\quad01$ | B |
| C | $00\quad01\quad00\quad10\quad11\quad01\quad11\quad10$ | D |
| D | $00\quad01\quad11\quad10\quad11\quad01\quad00\quad10$ | C |
| E | $00\quad01\quad11\quad10\quad00\quad01\quad11\quad10$ | E |
| F | $00\quad01\quad11\quad10\quad00\quad10\quad11\quad01$ | A |

The row now holds twelve returns. Order within a return matters. The order in which the twelve returns occupy the row makes no difference. I told the machine that every request through four places had received a yes. I promised one fixed rule for complete rows. I let it ask twelve questions in three groups of four. I supplied no list of possible rules.

Two of the questions it chose were these.

| Complete row | $00$ | $01$ | $10$ | $11$ | My answer |
|:---|---:|---:|---:|---:|:---:|
| Six A and six C | 24 | 24 | 24 | 24 | No |
| Six A and six F | 24 | 24 | 24 | 24 | Yes |

**The machine had arranged for me to give it opposite answers while all four joint counts stayed the same.**

## 216.8. Can B be its own partner?

The machine proposed that I needed as many A as F and as many C as D. It let me fill any places left over with B or E. It explicitly left open the possibility of other rules.

This agreed with all twelve readings. The machine committed to its rule before seeing eight new requests. It got seven right. It answered yes to this one.

$$
C\ C\ C\ A\ A\ F\ F\ D\ D\ E\ B
\qquad (216.1)
$$

I fill the last place with D. That takes care of C and D. A and F match. One E and one B remain. I must answer no.

Read B beginning two changes farther along. I have its complement. How many B have I put in the row?

**I can read the same occurrence twice. I still need a second occurrence to make a pair.**


## 216.9. What did the error count?

Write $a,b,c,d,e,f$ for the numbers of returns requested. The machine gave me the first of the following two counts. The second is the number of places I need under pairing.

$$
L=b+e+2\max(a,f)+2\max(c,d)
\qquad (216.2)
$$

$$
K=L+(b\bmod 2)+(e\bmod 2).
\qquad (216.3)
$$

**Theorem 216.2 (The missing pair).** In $2m$ places the proposed rule and pairing give different answers exactly when $L=2m$ and both $b$ and $e$ are odd.

**Proof.** Bring each of A and F up to the larger of their two counts. Do the same with C and D. This uses $L$ places. Under pairing I must also bring each of B and E to an even count, using $K$ places. I can fill the remaining places under the first rule with B and under the second with pairs of B.

If just one count is odd, $L$ is odd. Whenever it fits, I have at least one place to spare. If both are odd, $L$ is even. Whenever I have any room left, I have at least two places. $\square$

Five A, one B and one E suffice to expose the error. The five F use all five vacant places. Through six places I can always supply every partner. The machine had been free to ask this seven-place question all along.

## 216.10. Did the machine correct itself?

I told it that at least one forecast had failed. I did not say which. It proposed dropping the C and D requirement and asked for seven C. I answered no. Its proposed revision had already failed. Four A with four C had received a no that the revision would have turned into a yes.

I asked it to check the proposal against its twelve original readings. It located that contradiction, proposed even counts of B and E separately and identified (216.1) as the missed forecast. I left the score at seven of eight.

There are $\binom{18}{6}-1=18{,}563$ nonempty requests when I count each choice of multiplicities once. I evaluated the two written rules on that list. The first let through 560 requests that I had to refuse. The revision agreed with my answers throughout.

The machine still called its revision a hypothesis. Take the original twelve readings. Of the 6,188 possible complete rows, my five negative answers excluded 392. Keep my 84 paired rows. I can add any selection of the other 5,712 surviving rows without changing one of those twelve answers. That gives at least $2^{5712}$ possible rules.

I had checked its answer against a rule I knew. What would the machine have to ask to establish the same agreement for itself?


## 216.11. How many yeses would I need?

Suppose I suggest complementary pairing. Let the machine test that suggestion against **every** choice of which complete rows to admit, subject only to the conditions I gave it in §216.7. Count two rules as the same when they admit the same complete rows. I am asking how many answers suffice to certify pairing when pairing is in fact the rule. Start with the old readings through four places, before any of the twelve new questions.

A complete row has six pairs. There are four kinds, AF, CD, BB and EE. Distribute the six among the four kinds. I get

$$
\binom{6+4-1}{4-1}=84
\qquad (216.4)
$$

different complete rows. Asking for each one in full will establish that I admit all 84.

Could a single yes establish that I admit two of them? Remove one row from my list. A yes changes to a no only if that row was the **only** way to finish the request. A single yes can therefore exclude at most one of the 84 possible deletions.

Every deletion respects the old readings. With at most four prescribed returns I can supply partners for all four and still have room to choose at least one more pair in several ways. No old yes depends on one complete row.

I need at least 84 yeses. They leave open whether I admit something else.

## 216.12. How many different ways can I first say no?

Call a request a *minimal refusal* if I say no to it and removing any one occurrence gives a yes. Every refusal contains one. Keep removing occurrences as long as I still say no.

Count the pairs I need in the four groups.

$$
x=\max(a,f),\quad y=\max(c,d),\quad
u=\lceil b/2\rceil,\quad v=\lceil e/2\rceil .
\qquad (216.5)
$$

For a minimal refusal these four numbers sum to seven. Removing one occurrence can save at most one pair. In the AF group only one of A or F can be present. Otherwise I can remove one from the smaller side without saving a pair. The same holds for CD. Each positive count of B or E must be odd, since removing one from an even count saves no pair.

Conversely, under these conditions every removal saves one pair and brings the number down to six. This describes every minimal refusal that fits on the instrument.


## 216.13. Can one no do the work of two?

There are $\binom{10}{3}=120$ ways for the four numbers in (216.5) to sum to seven. For the first count use A whenever $x$ is positive and C whenever $y$ is positive. I get $\binom93=84$ more choices by using F where $x>0$, another 84 by using D where $y>0$, and $\binom83=56$ by making both exchanges.

If $u>0$ I need $2u-1$ copies of B. The same count applies to E with $v$. Only two selections require more than twelve places, thirteen B alone and thirteen E alone. I have

$$
120+84+84+56-2=342
\qquad (216.6)
$$

minimal refusals. A no to each excludes every complete row outside the 84.

One no can exclude many complete rows. For each minimal refusal I will construct a complete row that contains it and contains no other minimal refusal.

Take five A, one B and one E. Add three F, one B and one E. To require seven pairs from this row I have to keep all five A, at least one B and at least one E. I am back to the refusal I started with.

## 216.14. What would settle the question?

**Theorem 216.3 (Certifying the twelve-place rule).** Under the conditions of §216.11 the smallest number of further yes-or-no readings that establishes the complete list admitted by pairing is $84+342=426$. Choosing the next question after seeing the earlier answers leaves this minimum unchanged.

**Proof.** Begin with any minimal refusal. If it has $x>0$ copies on one side of AF, I can add up to $x-1$ on the other side. Keep the original side strictly larger. Do the same for CD. For every positive odd count of B or E I can add one of that kind.

These additions can bring the width to $14-r$, where $r$ counts the nonempty groups among AF and CD. Since $r\leq2$, stop at twelve. The four required pair counts still sum to seven. Any minimal refusal inside this full row must use all seven. The strict majorities fix the original sides, and the odd counts fix the original numbers of B and E. Only the starting refusal remains.

Make 342 alternative rules by adding one of these full rows at a time to the 84. No addition disturbs a yes. A no that changed under two additions would have to fit inside both added rows. It contains a minimal refusal, and those rows have none in common.

Each actual answer therefore excludes at most one of the 426 single changes. Any surviving change gives the same answers and hence the same next questions throughout the inquiry. The 84 full requests and 342 minimal refusals suffice. $\square$


## 216.15. What if every machine passes?

I can separate the two rules of §216.9 with one question about seven places. I need 426 answers to certify the same pairing rule against every allowed alternative. The row still holds twelve returns. The difference lies in what I have asked the observer to establish.

An AI administrator ran the simulated instrument for four fresh sessions of one model, GPT-6. It knew the rules. Five guided points came from executable tests, predictions and identifications. The administrator judged five from the written arguments. All three guided sessions scored ten. The discovery experiment followed, with its eight forecasts scored separately.

Suppose every other machine I try earns the same ten. Have I shown that no question in the test can distinguish them?

How many kinds of return did each use in the second experiment? One in C. Two in A and B. I could distinguish the experiments in the original record. When I replaced each completed test with its score I gave all three the same reading.

[Addendum 185, §8](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.md) asked what a surviving reading can tell me. Here I can recover a difference in method by returning to the record. A difference in ability would take another experiment to establish.

## 216.16. Whose intelligence did I test?

In recursive replacement the enclosing One defines which ones can take a place in it. The eight readings took one place as a return. Sixteen returns took one place as a question. A question and its answer took one place in a record the machine could use in choosing its next question. I in turn took the completed inquiry as one performance.

At each replacement I have to say which distinction I can still read. At the last one I lost a distinction that the machine had made.

**I propose to call this capacity experimental intelligence. The observer recognizes a limit of its own resolving power and devises a comparison that crosses it.**

To test it I ask the observer to establish the limit, predict what each alternative would give under the proposed change and use the reading. I change the alternatives so the old experiment fails. I include a control that leaves both answers open.

A refusal to imitate me tells me little by itself. A refusal to identify my rule, accompanied by a proof and the experiment that would decide it, gives me something I can check. Whether a particular organization is conscious is a further question, considered in [Addendum 211, §§10–16](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-211-retained-closure-and-the-readability-of-consciousness.md).

**The machine changed the question so that it could tell my two rules apart. I replaced three different experiments with three tens and could no longer tell them apart.**

### Formal verification and experimental record

Lean checks the two thresholds, the control, the missing pair, the minimal refusals, the certification arguments and the numerical sums. The proof in §§216.11–14 connects these results. Independent code checks the counts and the pilot readings. The archive preserves the prompts, replies and scoring.
