---
r2d_id: "addendum-217"
title: "R²D Addendum 217 — What Must Different Intelligences Agree Upon?"
subtitle: "What each of us can tell and what we can tell together"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 217
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-27"
promotion_basis: "explicit_author_authorization_2026-12-27"
date: "2026-12-27"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 27, 2026  
**Status:** Author-approved for canon publication

**I could see one myosin head. You could see the other. We established that both heads were attached. Which of us saw two attached heads?**

## 217.1. When did we look?

Consider again the two heads of [Addendum 214, §1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-214-what-must-occur-together.md). Give each of us a sheet of paper. Write $1$ for attached and $0$ for detached. Suppose the muscle admits all four assignments at the instant we read it.

| My sheet | Your sheet | How many heads are attached? |
|:---:|:---:|:---:|
| 0 | 0 | 0 |
| 0 | 1 | 1 |
| 1 | 0 | 1 |
| 1 | 1 | 2 |

I read $1$. You read $1$. We can answer the question if we made our marks at the same instant.

Take two readings instead. I give you my two marks, a zero and a one. You give me yours, also a zero and a one. I have cut the paper between the marks and mixed up the order. Did we ever see both heads attached?

Pair my one with yours and the answer is yes. Pair my one with your zero and the answer is no. I have returned every mark to you.

**I lost which two marks counted as one observation.**

## 217.2. Which answer could we each have given?

Restore the correspondence. Cover my sheet and ask which of the four assignments you can distinguish. Now cover yours. Each of us can distinguish two classes. Together we can distinguish four.

Find one question about the assignment whose answer can vary and that either of us can answer correctly alone in every case.

My answer has to be the same for $00$ and $01$. Yours has to be the same for $01$ and $11$. Mine has to be the same for $11$ and $10$. If we can each give the answer, it has to be the same in all four cases.

**There is no such question. Together we can answer every question about the assignment.**

<!-- page -->

## 217.3. What did we agree upon?

We agreed on what we would count as one observation. The enclosing comparison supplied the two places and specified which readings belonged together. Looking at either sheet in isolation, I cannot recover that agreement from the marks.

In R²D the enclosing One defines the compatible ones. At one boundary a number of possible assignments take one place as my reading. At another the same assignment contributes to a different classification. A completed pair of readings can in turn take one place in a record of the muscle. The two sheets give different ways of resolving the same One.

Let $X$ be the nonempty domain of complete possibilities admitted by one comparison. Write $H(x)$ and $A(x)$ for the two readings of $x$. The letters can stand for a human and an AI. Nothing in the argument requires either reader to be human.

I can answer a question $f$ from my reading alone exactly when

$$
H(x)=H(y)\ \Longrightarrow\ f(x)=f(y).
\qquad (217.1)
$$

The necessity follows by giving me the same reading twice. For sufficiency, take any possibility giving the reading and report its answer. Equation (217.1) makes the choice immaterial. This establishes that an answer exists. Learning how to give it is a separate problem.

## 217.4. Which replacements preserve an answer?

**Theorem 217.1.** For an answer each of us can give independently, I can replace an assignment by another whenever *either* reading stays the same. I can make any finite succession of those replacements. For an answer we can give together, a replacement must preserve *both* readings to guarantee that it preserves every such answer.

**Proof.** Write $E_H$ and $E_A$ for equality under the respective readings. Let $\operatorname{Eq}$ include every pair joined by a chain of zero or more of the indicated replacements. The two classifications are

$$
\mathcal C=X/\operatorname{Eq}(E_H\cup E_A),
\qquad
\mathcal J=X/(E_H\cap E_A).
\qquad (217.2)
$$

An answer each can give survives every step by (217.1). Conversely, either reading identifies a single chain class. This is [Addendum 139, Theorem 6](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-139-observational-coherence-across-recursive-backgrounds.md). Apply (217.1) to the ordered pair of readings to obtain the second classification. A change in either coordinate changes at least one answer we can give together. $\square$

On the same domain, adding a reader can reduce what every reader can recover independently. Keeping the additional reading with the others can increase what the readers can recover together.

<!-- page -->

## 217.5. How many answers can we distinguish together?

Count distinct readings that occur among the admitted possibilities. Let $h$ and $a$ be the two separate counts. Let $c$ and $j$ count the common and joint classes in (217.2). A thousand realizations giving the same pair of readings contribute one to $j$. We are counting possible answers to the question “Which pair did you read?”

**Theorem 217.2.** For finite readings the four counts are possible together exactly when $1\le c\le\min(h,a)$ and

$$
h+a-c\ \le\ j\ \le\ (h-c+1)(a-c+1)+c-1.
\qquad (217.3)
$$

**Proof.** Put my readings down the side of a table and yours across the top. Mark a square if the enclosing comparison admits the pair. Omit unused labels. The number of marks is $j$.

Starting at a mark, move to any mark in its row or column. Collect all the marks reachable by repeating this operation. By (217.2) they form one common class. Each row and each column belongs to just one such class.

Suppose a class uses $r$ rows and $s$ columns and contains $e$ marks. Its first mark supplies one row and one column. Until I have the whole class, some mark I have yet to collect shares a row or column with a mark I have collected. Otherwise I could never reach it. Each new mark can introduce at most one additional label. Thus

$$
r+s-1\le e\le rs.
\qquad (217.4)
$$

Sum the lower counts over the $c$ classes. This gives $h+a-c$. Within one class the excess over its lower count is at most $(r-1)(s-1)$. The sum of these products cannot exceed the product of the two sums, since all the omitted cross terms are nonnegative. The total excess is at most $(h-c)(a-c)$. Adding this to the lower count gives (217.3).

**Can I make every count between the two?** Give $c-1$ classes one mark each, all in separate rows and columns. The remaining rectangle has $h-c+1$ rows and $a-c+1$ columns. Mark its entire first row and first column. Every mark in the rectangle can now reach every other. I have the lower count. Fill any number of the remaining squares. Each adds one joint reading and leaves all three other counts unchanged. $\square$

For instance, give me three rows, three columns and one common class. I place five marks along the two sides that meet at the top left corner. The four vacant squares admit any increase from zero to four.

**I can prescribe any whole number in the interval before drawing the table.**

<!-- page -->

## 217.6. Does agreement improve resolution?

Give us a hundred readings apiece. I have calculated the least and the most we can distinguish together as I vary the number of classes each of us can recover independently.

| Common classes | Least joint count | Greatest joint count |
|---:|---:|---:|
| 100 | 100 | 100 |
| 75 | 125 | 750 |
| 50 | 150 | 2,650 |
| 25 | 175 | 5,800 |
| 1 | 199 | 10,000 |

Read the last row with care. If all I know is that each observer has a hundred readings and the common classification has one class, the two possible extremes differ by 9,801 joint readings.

The difference between the endpoints is exactly

$$
j_{\max}-j_{\min}=(h-c)(a-c).
\qquad (217.5)
$$

**Corollary 217.2.1.** The joint count exceeds both separate counts if and only if

$$
c<h\quad\text{and}\quad c<a.
\qquad (217.6)
$$

**Proof.** Under both inequalities the lower count already exceeds both individual counts. If $c=h$, both endpoints equal $a$. If $c=a$, both equal $h$. $\square$

Return to the muscle. Let the two heads be permitted to occupy $00$, $01$ and $10$. Each of us can still see a zero or a one. The three marks belong to one common class. Now permit $11$. All three earlier counts stay fixed. The joint count increases from three to four.

Before that change, either of us could answer “Were both attached?” without looking. After the change, we may have to look at both sheets.

**An increase in joint resolving power can accompany the loss of an answer each of us could give alone.**

Here I changed which assignments the muscle could occupy. I could also have left the muscle alone and uncovered a previously hidden reading. The two experiments can give the same change in a table of readings. To tell them apart I must say whether I altered the preparation or the measurement.

<!-- page -->

## 217.7. Can we agree on everything and still need an experiment?

Turn to the first row of the table. Give each of us a dial with a hundred positions. Each position of mine corresponds to exactly one of yours and conversely. I have numbered my positions. You have numbered yours. You have covered your numbers.

We make a comparison. I select one of my positions and you tell me its number on your dial. How many comparisons do I need to translate every reading?

You assure me at first that the dials turn together, one division at a time in the same direction, with an unknown displacement between their zeros. I put my dial at zero. You say 37. I can now give your reading at every position of mine.

You then disconnect the dials and wire the hundred positions together in any one-to-one correspondence. I put mine at zero. You say 37 again. What else have I learned?

**Theorem 217.3.** For $n\ge2$ positions, one paired reading is necessary and sufficient to identify an unknown cyclic displacement. An unrestricted one-to-one correspondence requires exactly $n-1$ paired readings in the worst case, even when I can choose each position after hearing every earlier answer.

**Proof.** In the first experiment your reading at my position $i$ is

$$
(i+d)\bmod n.
\qquad (217.7)
$$

My zero gives $d$. With no reading, at least two displacements remain possible.

In the second experiment I ask about $n-1$ distinct positions. The only unused answer belongs to the last position. If I ask fewer questions, at least two positions remain untested. Exchange the wires on those two positions. Every answer I received stays the same. My first question was the same, and identical earlier answers lead me to the same next question. I therefore obtain the same complete record with two different wirings. $\square$

| Experiment with 100 positions | $h$ | $a$ | $c$ | $j$ | Paired readings needed |
|:---|---:|---:|---:|---:|---:|
| Displaced zero | 100 | 100 | 100 | 100 | 1 |
| Arbitrary wiring | 100 | 100 | 100 | 100 | 99 |

Within one wiring, I count the positions we can tell apart. In the calibration experiment, I count how many questions I need to tell the wirings apart.

**We can distinguish exactly the same things and still have to discover which of your distinctions corresponds to which of mine.**

<!-- page -->

## 217.8. What is the geometry of an AI?

I can make the question precise for one comparison inside a transformer. In [Addendum 191, §6](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-191-information-does-not-push.md) I held the values fixed and changed the query. The answer changed. Here I change the entire table of queries and the entire table of keys and keep every answer.

A transformer uses learned comparisons among representations in context. In [scaled dot-product attention](https://proceedings.neurips.cc/paper_files/paper/2017/file/3f5ee243547dee91fbd053c1c4a845aa-Paper.pdf), each query $q$ is compared with each key $k$. Write them as columns. Before scaling, the comparison gives $q^\top k$. Let $M$ be any invertible matrix of the appropriate size. Make the replacements

$$
q'=Mq,\qquad k'=(M^{-1})^\top k.
\qquad (217.8)
$$

**Theorem 217.4.** Every query–key score survives (217.8). With the values and the rule for reading the scores fixed, the output survives as well.

**Proof.** Compare any pair in exact arithmetic.

$$
(q')^\top k'=q^\top M^\top(M^{-1})^\top k=q^\top k.
\qquad (217.9)
$$

The entire table presented to the fixed calculation is unchanged. $\square$

Did I preserve the geometry of the queries? Send $(x,y)$ to $(x+y,y)$ and send each key $(u,v)$ to $(u,v-u)$. Multiply the corresponding entries and add them. I obtain $(x+y)u+y(v-u)=xu+yv$.

| What I compare | Before | After |
|:---|:---:|:---:|
| First query | $(1,0)$ | $(1,0)$ |
| Second query | $(0,1)$ | $(1,1)$ |
| Squared length of the second | 1 | 2 |
| Dot product of the two queries | 0 | 1 |

Two perpendicular queries ceased to be perpendicular. Every comparison of a query with a key gave its original answer.

In the language of recursive replacement, each original pair and its replacement can occupy the same place in the score table. The distinction lies in the words *with a key*. A later operation that measured the length of the query would detect the change. This argument concerns the vectors at the point of comparison in one attention operation. A complete machine makes many other comparisons.

**I can specify exactly which geometry I changed and exactly which relationship I preserved.**

<!-- page -->

## 217.9. Which of us increased the resolving power?

In [Addendum 216, §§3–6](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-216-who-is-taking-the-turing-test.md), I let a machine prescribe 73 returns at a time. The machine specified a comparison requiring 117. The administrator supplied the wider comparison in the simulated experiment.

The machine could establish mathematically which question would separate two possible rules before it could obtain the answer. In a physical experiment I would still have to establish that I could make the proposed comparison and determine which answer nature gave.

If I hand the machine only my record $H(x)$ and fix everything else it uses, its reply is some $g(H(x))$. Then

$$
H(x)=H(y)\ \Longrightarrow\
(H(x),g(H(x)))=(H(y),g(H(y))).
\qquad (217.10)
$$

The machine can show me a consequence I have missed. To separate these two cases it can also tell me which measurement to make tomorrow.

## 217.10. How would I test our collaboration?

In my own work I have spent years learning which changes in a muscle preparation I can resolve. A machine can quickly try many ways of replacing a record by a result I can use in the next comparison. Both of us can resolve and both can replace. I would test the proposed division of labor by exchanging our places.

Give one participant control of the measurements and ask the other to derive a rule that predicts the answer on a new preparation. Compare two people, two machines and the two orders of the mixed pair. Keep the available instruments, time and number of requests fixed. Include each participant working alone.

Use the dials first. Announce the family of wirings and conceal the wiring. Change the displacement between trials. Then allow arbitrary wiring. Ask for the untested readings, the predictions that remain open and the least additional measurement that settles each claim. Repeat after removing the pairing of the marks. For this control return only the two unordered lists from a complete sweep. Every wiring gives the same two lists.

Score a correct prediction and a correct demonstration of insufficient evidence separately. Require predictions before revealing a test result. To support my proposed division of labor, the mixed pair with the human selecting the observations should outperform the reverse order and the better individual under the same conditions. A study of [106 human–AI experiments](https://doi.org/10.1038/s41562-024-02024-1) found that on average the combinations fell short of the better individual performer. The arrangement deserves a test.

**This is a proposed experiment. The dial proof supplies the answers against which to score it.**

<!-- page -->

## 217.11. What must two physical theories agree upon?

I give you the pressure and volume records of one heartbeat. You calculate the work the ventricle delivered. I draw a loop and measure its signed area. A third investigator replaces the entire loop by two pressures and a volume change.

In the rectangular example of [Addendum 178, §1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-178-information-and-recursive-replacement.md), the ventricle ejects $\Delta V$ at $p_H$ and fills by the same amount at $p_L$. With work delivered taken as positive,

$$
W=-\oint p\,dV=(p_H-p_L)\Delta V.
\qquad (217.11)
$$

Now shift the pressure record by half a cycle in that equal-duration example. I have preserved every pressure, every volume, both extremes and the magnitude of the area. I have reversed the sign of the calculated work.

A description giving only the magnitude can pass every test of magnitude. Ask which way the work went and I have changed what that description must preserve. A formula using the two extreme pressures can also fail when I let pressure vary during ejection.

**What survived replacement depends on what I allowed to change and what I required the replacement to do.**

## 217.12. What if the geometries have nothing else in common?

Let $u$ range over specified comparisons on a common domain. Include whether a preparation is admitted among the answers when that is at issue. Let $f_u(x)$ be the answer required of a successful account. The full record of required answers distinguishes $x$ from $y$ exactly when at least one comparison does.

If two descriptions each suffice for every one of these answers, then every $f_u$ is readable from their common classification by Theorem 217.1. If each description distinguishes two cases exactly when a required answer differs, the two descriptions have identical classes up to a change of names. Indeed, both identify precisely the cases for which

$$
f_u(x)=f_u(y)\quad\text{for every }u.
\qquad (217.12)
$$

If I drop the requirement of minimality, either description may retain additional distinctions. Recursive replacement alone supplies no guarantee of a varying answer common to all geometries. To establish one, I have to exhibit the enclosing comparison under which they are replacements for one another.

**Agreement on the observations made so far leaves open which untried comparison will distinguish the theories.**

<!-- page -->

## 217.13. Why undertake the R²D Critical Evaluation Project?

AI has made it possible for many more investigators to develop mathematical descriptions of nature and follow their consequences. Each investigator may believe they have discovered the fundamental geometry of nature. Where their predictions conflict under the same conditions, they cannot all be right. Collectively, they may be participating in the discovery of something more fundamental than geometry itself.

R²D begins by asking what counts as One, which ones can take a place in it and which can occur together. A completed realization can itself count as one in a further comparison. I can ask these questions before choosing a unit of length or time, assigning a dimension to space or representing a distinction as information.

This gives the project a unitless, dimensionless starting point. The counting framework requires no particular physical geometry. To compare two theories I first have to establish which preparations and observations in one correspond to which in the other. Translating the two dials illustrates how much work that first step can take.

For each proposed theory I want to give its author and its readers an account of four things.

1. **What did the theory preserve?** Specify an observation or relationship and show how to recover it in the proposed description.
2. **What did it introduce?** Identify the additional assumption or measurement that makes the recovery possible.
3. **What did it leave open?** Where possible, exhibit two admissible possibilities that give the same record and different answers to a further question.
4. **What would decide it?** Specify a comparison, predict the answers and establish whether the comparison can be made.

A relationship may turn up in a hundred theories because every investigator started by assuming it. The most instructive submission may be the first to leave it out. If that theory recovers the observation, I have learned something about the assumption. If it fails, I can look for the precise distinction it lost. To claim necessity I still owe a proof covering the proposed class of replacements.

I would submit R²D to the same examination.

What must different intelligences agree upon? For the same experiment they must preserve whatever distinctions a correct answer requires. They can disagree about how to draw them.

**The multiplicity of theories is itself a resource for scientific discovery.**

### Formal verification

The [accompanying Lean project](https://github.com/r2dscience/r2d-lean/tree/main/Addendum217) checks the two classifications, the complete range of finite counts, the dial experiment, the change of attention coordinates and the limits of processing a fixed record. Its proof guide separates the mathematical results from the physical interpretations and the proposed collaboration test.
