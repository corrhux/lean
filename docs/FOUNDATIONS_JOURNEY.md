# From Counting to Proof

*A journey through logic, set theory, type theory, and theorem proving, and how each layer builds the next.*

---

## How to read this document

This document is written for a reader who knows how to add and subtract and not much more, but who wants to reach the point of understanding — and using — a modern proof assistant such as Lean 4. It is not a textbook with hundreds of exercises. It is a **map with explanations**: it tells you what each subject is, *why* it exists, what problem it solved, what it left unsolved, and how that unsolved problem became the starting point of the next subject.

Three kinds of highlighted box appear throughout:

> **⭐ Key point.** A salient idea you should be able to restate in your own words before moving on.

> **🔗 Bridge.** How the current idea feeds into a later layer. These boxes are the "relationships" thread of the document; if you read only these, you get the skeleton of the whole story.

> **⚖️ Why this choice?** A design decision — in a foundation, a logic, or a proof assistant — and the reasons it was made the way it was.

> **🧩 Running example.** The same small theorem — *every natural number is even or odd* — shown at the current layer. These boxes sit right after each Bridge, so every relationship between layers is illustrated on one familiar example.

### The running example: even and odd

Abstract relationships are easier to see on a concrete case, so one example runs through the entire document:

> ***Every natural number is even or odd.***
>
> Even(*n*) means *n* = *m* + *m* for some number *m*; Odd(*n*) means *n* = *m* + *m* + 1 for some *m*.

It was chosen because it needs nothing beyond addition, yet it touches every layer of the journey:

| Layer | What the running example becomes |
|---|---|
| Arithmetic and algebra | a definition with a variable, and "double/halve" as a pair of inverse functions |
| Logic | a statement with ∀, ∃ and ∨, proved by induction; its companion "never both" uses ¬ and ∧ |
| Set theory | *E* ∪ *O* = ℕ and *E* ∩ *O* = ∅; parity as a quotient; doubling as a bijection |
| Computation | the recursive program `isEven`, and the Church-numeral term λ*n*. *n* not true |
| Formal logic | a natural-deduction derivation; a constructive proof that needs no excluded middle |
| Curry–Howard | the proof *is* a program that halves a number and reports the remainder |
| Dependent types | `Even n` is a type; ∃ versus Σ decides whether the half can be extracted as data |
| Lean | a ten-line machine-checked theorem (Appendix A) |

Every **🔗 Bridge** box is followed by a **🧩 Running example** box showing that bridge on this one theorem. Chapter 34 traces the example end to end, and Appendix A collects all of its Lean code in one file.

Code samples are written in **Lean 4** syntax. They are illustrative; you do not need to run them to follow the text, but typing them into the Lean web editor (live.lean-lang.org) is an excellent way to make them real. Whenever a piece of Lean notation appears for the first time, a comment starting with `-- syntax:` just above that line explains it briefly; other comments (starting with `--`) explain what the code means. Symbols such as →, ∀, ∧ or ⟨ ⟩ are typed in the editor with a backslash shortcut, which the syntax comments give (for example `\to` for →).

---

## The map of the journey

```
 LAYER 0   Arithmetic ──► Algebra: symbols, variables, functions
              │
 LAYER 1   Logic and proof: connectives, quantifiers, proof techniques
              │
      ┌───────┴──────────────────────────┐
 LAYER 2   Set theory                 LAYER 3   Computation and types
   naive sets → infinity →               functional programming →
   paradoxes → ZFC axioms                lambda calculus → simple types
      │                                     │
      └───────┬──────────────────────────┘
 LAYER 4   Logic as a formal system: natural deduction, sequents,
           classical vs intuitionistic logic, semantics
              │
 LAYER 5   The Curry–Howard correspondence: propositions = types,
           proofs = programs; isomorphisms; categories
              │
 LAYER 6   Dependent type theory: Π and Σ, Martin-Löf type theory,
           inductive types, equality, universes, the Calculus of
           Inductive Constructions
              │
 LAYER 7   Set theory vs type theory: the comparison, and why
           different foundations were chosen for different jobs
              │
 LAYER 8   Theorem proving in practice: kernels, tactics, Lean, Mathlib
              │
 BRANCHES  Category theory · Homotopy type theory · Computability and
           incompleteness · Proof theory · Model theory · other provers
```

There are two "streams" that start separately and merge. The **mathematical stream** (logic → sets) asks: *what is true, and what counts as a proof?* The **computational stream** (programs → lambda calculus → types) asks: *what can be computed, and how do we stop programs going wrong?* The central surprise of the twentieth century, in this area, is that **these two streams are the same river**. Type theory is where they meet, and proof assistants are what you build at the confluence.

---

## Table of contents

**Part I — Foundations of Mathematical Thinking**
1. What mathematics actually is
2. From arithmetic to algebra: symbols, variables, functions
3. Logic I: propositions and connectives
4. Logic II: quantifiers, predicates, and proof

**Part II — Set Theory**

5. Naive set theory
6. Infinity and the sizes of sets
7. The foundational crisis
8. Axiomatic set theory: ZFC

**Part III — Computation and Types**

9. Functional programming: computing with functions
10. The lambda calculus
11. Simple types

**Part IV — Logic as a Formal System**

12. Syntax, semantics, soundness, completeness
13. Natural deduction and the sequent calculus
14. Classical logic
15. Intuitionistic logic
16. Bridges between classical and intuitionistic logic

**Part V — The Great Correspondence**

17. Curry–Howard: propositions as types
18. Classical logic and control
19. Isomorphisms, the arithmetic of types, and a first look at categories

**Part VI — Dependent Type Theory**

20. Dependent types: Π and Σ
21. Martin-Löf type theory
22. Inductive types: recursion and induction are one thing
23. Equality
24. The Calculus of Inductive Constructions and Lean's design

**Part VII — Set Theory versus Type Theory**

25. A side-by-side comparison
26. Why the different choices were made

**Part VIII — Theorem Proving**

27. How a proof assistant works
28. A guided tour of Lean 4
29. Mathlib and the practice of formalization

**Part IX — Branches**

30. Category theory
31. Homotopy type theory and univalence
32. Computability and incompleteness
33. Proof theory, model theory, and other proof assistants

**Part X — Synthesis**

34. The whole picture: how the layers pour into each other
35. A study plan, a reading list, and a glossary

**Appendix A** — The running example in Lean


---

# Part I — Foundations of Mathematical Thinking

## Chapter 1. What mathematics actually is

Most people meet mathematics as a set of procedures: how to add columns of numbers, how to do long division, how to solve for *x*. Those procedures are real mathematics, but they are the *output* of mathematics, not its essence. The essence is this:

> **⭐ Key point.** Mathematics is the study of what *must* follow from precisely stated assumptions. A mathematician picks some starting definitions and rules, and then discovers — by reasoning alone — what those definitions and rules force to be true.

A good analogy is a board game. Chess has a small set of rules: how each piece moves, what checkmate is. From those rules alone, without anyone needing to play, certain facts follow: a king and a single knight cannot force checkmate against a lone king; a bishop always stays on squares of one colour. Nobody "decided" those facts. They are consequences of the rules. Mathematics is the same activity, played with rules about numbers, shapes, collections, functions, and — as we will see — about reasoning itself.

### Definitions, axioms, theorems, proofs

Four words carry the whole subject:

- A **definition** gives a precise name to a precisely described thing. "An *even* number is a whole number that equals 2 times some whole number."
- An **axiom** is a starting assumption that we accept without proof. "For every whole number there is a next one."
- A **theorem** is a statement that has been shown to follow from the axioms and definitions. "The sum of two even numbers is even."
- A **proof** is the argument that shows it. "If *a* = 2*m* and *b* = 2*n*, then *a* + *b* = 2*m* + 2*n* = 2(*m* + *n*), which is 2 times a whole number, so it is even."

Read that proof again slowly. It uses nothing except the definition of "even" and a rule of arithmetic (that 2*m* + 2*n* = 2(*m* + *n*)). That is the whole art: chaining small, undeniable steps until you reach something that was not obvious at the start.

### Why precision matters

Everyday language is ambiguous. "Every student read a book" might mean that each student read some book (possibly different ones) or that there is one book every student read. In daily life context resolves this; in mathematics an error of this kind can make a "proof" of something false. So mathematics gradually developed its own symbolic language, and in the late nineteenth and twentieth centuries mathematicians pushed this all the way: they asked whether *every* step of *every* proof could be made so precise that a machine could check it.

That question is the thread that runs through this entire document. It produced formal logic, axiomatic set theory, type theory, and finally theorem provers — programs that check proofs with complete rigour.

> **🔗 Bridge.** The idea of "a proof so precise a machine could check it" is the destination. Every later layer — logic, sets, types — is a step in making the notion of *proof* itself into a precise mathematical object. When you finally use Lean, you are using the end product of a 150-year project to make the word "therefore" exact.

> **🧩 Running example.** Throughout this document we follow **one statement** from start to finish: ***every natural number is even or odd.*** Here, at the start, it is an ordinary sentence a child could understand, and its proof is an informal argument ("count up from 0; the numbers alternate even, odd, even, odd…"). By the end (Chapter 28 and Appendix A) the same statement will be a Lean theorem, `∀ n : Nat, Even n ∨ Odd n`, checked by a machine — and we will have watched every layer of the journey change what the sentence *is*.

### Foundations: what is everything built from?

A curious feature of mathematics is that its subjects are built on top of each other. Fractions are built from whole numbers (a fraction is a pair of whole numbers, with some rules). Negative numbers are built from whole numbers too. Real numbers (like √2 or π) are built from fractions. If you keep asking "and what is *that* built from?", you eventually reach a **foundation**: a small system from which everything else can be constructed.

There are two main candidate foundations in use today:

1. **Set theory** — everything is built from *collections* ("sets").
2. **Type theory** — everything is built from *typed constructions*, which are closely related to programs.

A large part of this document is about these two foundations: how they work, how they differ, and why each was chosen for its purpose. A **logic** (classical or intuitionistic) is the set of rules for reasoning that sits underneath or inside each foundation.

> **⭐ Key point.** A *foundation* answers "what are mathematical objects?" A *logic* answers "what counts as valid reasoning?" Set theory and type theory are foundations; classical and intuitionistic logic are logics. In set theory the logic is a separate layer underneath; in type theory, as we will see, the logic is woven into the foundation itself.

---

## Chapter 2. From arithmetic to algebra: symbols, variables, functions

### The step from numbers to letters

Arithmetic talks about particular numbers: 3 + 4 = 7. Algebra talks about *any* number, by using a letter as a placeholder. When we write

  *a* + *b* = *b* + *a*

we are not talking about two particular numbers. We are making a claim about **all** pairs of numbers at once. The letters are **variables**: names for "whatever value you put here".

This single idea — that a letter can stand for an arbitrary value — is the doorway to everything that follows. Logic will add the words "for all" and "there exists" to talk about variables explicitly; type theory will say *what kind of thing* each variable stands for.

### Substitution

The basic operation on expressions with variables is **substitution**: replacing a variable by a value (or by another expression) everywhere it occurs. If *f* = *x* × *x* + 1, substituting 3 for *x* gives 3 × 3 + 1 = 10. Substituting (*y* + 1) for *x* gives (*y* + 1) × (*y* + 1) + 1.

Substitution sounds trivial, but it is so central that the entire lambda calculus (Chapter 10) is essentially a theory of substitution, and a surprising number of bugs in early logical systems came from doing substitution carelessly (accidentally "capturing" a variable that happened to share a name).

### Equations and rules of manipulation

Solving 2*x* + 3 = 11 means finding which value of *x* makes the statement true. We do it by applying **rules** that preserve truth: subtract 3 from both sides (2*x* = 8), divide both sides by 2 (*x* = 4). Each step is justified by a rule of arithmetic. This is a proof in miniature: a chain of justified steps from a starting statement to a conclusion.

> **⭐ Key point.** Solving an equation is already *rule-based symbol manipulation*. Formal logic and theorem proving are the same activity with the rules written down completely and explicitly.

### Functions

A **function** is a rule that takes an input and produces exactly one output. "Double it" is a function: 3 ↦ 6, 10 ↦ 20. We write *f*(*x*) = 2*x*, or in the notation we will use later, *x* ↦ 2*x*.

Important vocabulary:

- The **domain** is the collection of allowed inputs.
- The **codomain** is the collection the outputs live in.
- We write *f* : *A* → *B* to say "*f* takes inputs from *A* and gives outputs in *B*". **This arrow notation is the seed of type theory.** In type theory *A* → *B* will be a *type*: the type of functions from *A* to *B*. And through Curry–Howard it will also mean "*A* implies *B*".

Further vocabulary you will need:

- **Composition.** If *f* : *A* → *B* and *g* : *B* → *C*, then *g* ∘ *f* : *A* → *C* means "do *f*, then *g*". (Note the order: *g* ∘ *f* applies *f* first.)
- **Identity.** id(*x*) = *x*, the function that does nothing.
- **Injective** (one-to-one): different inputs give different outputs.
- **Surjective** (onto): every element of the codomain is hit by some input.
- **Bijective**: both. A bijection is a perfect pairing between *A* and *B*.
- **Inverse.** If *f* is bijective, there is a function *f*⁻¹ : *B* → *A* that undoes it: *f*⁻¹(*f*(*x*)) = *x* and *f*(*f*⁻¹(*y*)) = *y*.

> **🔗 Bridge.** A bijection with its inverse is the simplest example of an **isomorphism**: two things that are "the same up to renaming". Isomorphism will become one of the most important ideas in the document — Curry–Howard is an isomorphism between logic and computation (Chapter 17), type arithmetic is full of isomorphisms (Chapter 19), and homotopy type theory goes so far as to say isomorphic things are *equal* (Chapter 31).

> **🧩 Running example.** "Double it" is a function *d*(*n*) = *n* + *n* from the natural numbers to the even numbers. It is **injective** (different inputs give different doubles) and **surjective** onto the evens (every even number is some *n* + *n*, by definition). So it is a bijection, with inverse "halve it". Keep this pair (double, halve) in mind: it becomes a cardinality argument in Chapter 6, a type isomorphism in Chapter 19, and a computable proof in Chapter 17.

### Functions that take or return functions

So far, functions have taken numbers and returned numbers. The next step is small to state and large in its consequences: **a function is itself a thing**, and things can be handed to functions or handed back by them. Functions that take or return other functions are called **higher-order functions**.

A helpful picture: an ordinary function is a **machine**. You put a number in the hopper, and a number comes out of the chute. A higher-order function is a machine that works on *other machines*: either you feed it a machine, or it builds a machine and hands that to you.

Throughout this section we use three ordinary machines:

| Name | Rule | Examples |
|---|---|---|
| double | *x* ↦ *x* + *x* | double(3) = 6, double(10) = 20 |
| addOne | *x* ↦ *x* + 1 | addOne(3) = 4, addOne(10) = 11 |
| square | *x* ↦ *x* × *x* | square(3) = 9, square(10) = 100 |

#### Example 1: a function that takes a function — "twice"

"twice" takes a machine *f* and a number *x*, and runs *f* on *x* two times in a row:

  twice(*f*, *x*) = *f*(*f*(*x*))

Work it out by hand, always starting from the inside:

| Expression | Step 1 (inner *f*) | Step 2 (outer *f*) | Result |
|---|---|---|---|
| twice(double, 3) | double(3) = 6 | double(6) = 12 | **12** |
| twice(addOne, 3) | addOne(3) = 4 | addOne(4) = 5 | **5** |
| twice(square, 3) | square(3) = 9 | square(9) = 81 | **81** |

The *same* "twice" did three different jobs, because we fed it three different machines. "twice" does not know or care what *f* does; it only knows to use it two times. That is the power of taking a function as input: you write the *pattern* ("do it twice") once, and plug in the *action* later.

#### Example 2: "do it to every item" — map

Another very common higher-order function is **map**: it takes a machine and a list, and runs the machine on every item of the list.

- map(double, [1, 2, 3]) = [double(1), double(2), double(3)] = **[2, 4, 6]**
- map(addOne, [1, 2, 3]) = **[2, 3, 4]**
- map(square, [1, 2, 3]) = **[1, 4, 9]**

Think of a car wash on a conveyor belt: the belt (map) is the same every day; what changes is which machine stands over it — a washer, a painter, a polisher. Most of the loops a programmer would write by hand are really "map with some machine".

#### Example 3: a function that returns a function — the "adder factory"

Now the other direction. Define a machine called **adder** that takes a number *n* and gives back a *new machine*, "add *n*":

  adder(*n*) = the machine *x* ↦ *x* + *n*

adder is a **factory**: its output is not a number, it is a machine.

| You ask for… | You receive the machine… | Using that machine on 10 gives |
|---|---|---|
| adder(1) | *x* ↦ *x* + 1 (this is addOne!) | 11 |
| adder(3) | *x* ↦ *x* + 3 | 13 |
| adder(100) | *x* ↦ *x* + 100 | 110 |

We can give the produced machines names and keep them, like any other value: let addThree = adder(3); then addThree(10) = 13 and addThree(0) = 3. Or use the produced machine at once: adder(3)(4) means "build the add-3 machine, then feed it 4", which is 7. Read adder(3)(4) from left to right: first the factory runs, then its product runs.

#### Example 4: every two-input function is secretly a factory (currying)

Look again at adder(3)(4) = 7. That is just 3 + 4. So "addition of two numbers" can be seen in two ways:

- as a machine with **two input slots**: plus(3, 4) = 7, or
- as a **factory**: plus(3) is the "add 3" machine, and plus(3)(4) = 7.

Both views give the same answers, and you can always convert one into the other. Turning a two-input function into a factory is called **currying** (after the logician Haskell Curry). It means we never really need functions of two inputs: a factory that returns a one-input machine does the same job. Theorem provers and functional languages use this view everywhere — Lean writes the type of addition as `Nat → Nat → Nat`, which means `Nat → (Nat → Nat)`: "give me a number, and I will give you a machine that takes a number and returns a number".

A bonus of the factory view is **partial application**: you can supply just the first input and keep the resulting machine for later. map(adder(10), [1, 2, 3]) = [11, 12, 13] — we built an "add 10" machine on the spot and handed it to map.

#### Example 5: composition — a function that takes two machines and returns one

"Do *f*, then *g*" is itself a higher-order function. It takes two machines and returns a third, joined machine, written *g* ∘ *f*:

  (*g* ∘ *f*)(*x*) = *g*(*f*(*x*))

Order matters, and checking it by hand is a good exercise:

| Joined machine | Meaning | Applied to 5 |
|---|---|---|
| double ∘ addOne | add one, *then* double | addOne(5) = 6, double(6) = **12** |
| addOne ∘ double | double, *then* add one | double(5) = 10, addOne(10) = **11** |
| square ∘ double | double, then square | double(5) = 10, square(10) = **100** |
| double ∘ square | square, then double | square(5) = 25, double(25) = **50** |

#### Example 6: machines of machines of machines

Since twice takes a machine and (once given *x*) runs it twice, we can also view "twice *f*" as a new machine. Then we can feed *that* machine to twice again:

- twice(addOne) is the machine "add 2".
- twice(twice(addOne)) runs "add 2" twice: it is the machine "add 4". Applied to 0 it gives **4**.
- twice(twice(double)) doubles four times: applied to 1 it gives 1 → 2 → 4 → 8 → **16**.

Nothing new was needed to do this: once functions are values, they combine like any other values.

#### The same examples in Lean

```lean
-- syntax: `--` starts a comment; Lean ignores the rest of the line.
-- syntax: `def name (x : Nat) : Nat := body` defines a function named `name`.
--   `(x : Nat)` is an input called x of type Nat; `: Nat` after it is the output type;
--   `:=` separates the heading from the body (the rule that computes the output).
def double (x : Nat) : Nat := x + x
def addOne (x : Nat) : Nat := x + 1
def square (x : Nat) : Nat := x * x

-- Example 1: takes a function f as input
-- syntax: `(f : Nat → Nat)` is an input whose type is a function type (→ is typed \to).
-- syntax: `f (f x)` applies f to x by writing them side by side: no commas, and
--   parentheses only for grouping. `f x` in Lean is f(x) in school notation.
def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
-- syntax: `#eval e` runs e and prints the result (shown here in the comment).
#eval twice double 3      -- 12
#eval twice addOne 3      -- 5
#eval twice square 3      -- 81

-- Example 2: map runs a function on every item of a list
-- syntax: `[1, 2, 3]` is a list. `xs.map f` ("dot notation") means List.map f xs:
--   the thing before the dot is passed in as the list.
#eval [1, 2, 3].map double   -- [2, 4, 6]
#eval [1, 2, 3].map square   -- [1, 4, 9]

-- Example 3: returns a function
-- syntax: `fun x => x + n` is a function written on the spot, without a name
--   ("the machine that takes x and gives x + n"). The output type `Nat → Nat` says
--   adder returns a function.
def adder (n : Nat) : Nat → Nat := fun x => x + n
-- syntax: the output type can be left out when Lean can work it out (here: Nat → Nat).
def addThree := adder 3      -- a machine, kept under a name
#eval addThree 10            -- 13
-- syntax: `adder 3 4` means `(adder 3) 4`: application groups to the left.
#eval adder 3 4              -- 7

-- Example 4: partial application
-- syntax: parentheses make `adder 10` a single argument to map.
#eval [1, 2, 3].map (adder 10)   -- [11, 12, 13]

-- Example 5: composition (∘ is typed \comp)
-- syntax: `g ∘ f` is the joined machine "f first, then g".
#eval (double ∘ addOne) 5    -- 12
#eval (addOne ∘ double) 5    -- 11

-- Example 6: machines of machines
#eval twice (twice addOne) 0   -- 4
#eval twice (twice double) 1   -- 16
```

#### Reading the types

The arrow notation says exactly which kind of thing each name is. This is worth learning to read slowly, because later the same arrows will be read as logical implications.

| Name | Type | In words |
|---|---|---|
| `double` | `Nat → Nat` | takes a number, returns a number |
| `twice` | `(Nat → Nat) → Nat → Nat` | takes a **machine** and a number, returns a number |
| `adder` | `Nat → (Nat → Nat)` | takes a number, returns a **machine** |
| `adder 3` | `Nat → Nat` | a machine (the factory's product) |
| `adder 3 4` | `Nat` | a number |
| `(· ∘ ·)` on numbers | `(Nat → Nat) → (Nat → Nat) → (Nat → Nat)` | takes two machines, returns a machine |

Two reading rules:

- **Parentheses on the left of an arrow mean "takes a function".** In `(Nat → Nat) → Nat`, the input is a whole machine.
- **Arrows on the right group to the right.** `Nat → Nat → Nat` means `Nat → (Nat → Nat)`: a factory. That is why a "two-input" function and a factory are the same thing.

#### A common confusion: `twice double 3` versus `twice (double 3)`

These two lines look almost the same, but only the first one works:

```lean
#eval twice double 3      -- 12   ✅
#eval twice (double 3)    -- error ❌
```

The difference is entirely about **how Lean groups the words**. Recall the two rules from the syntax comments in the Lean examples above:

- **A space separates arguments.** `twice double 3` hands `twice` **two separate inputs**: first the machine `double`, then the number `3`.
- **Parentheses glue things into one argument.** `twice (double 3)` hands `twice` **one input**: whatever `double 3` works out to.

So the two lines mean:

| You write | Lean reads it as | What `twice` receives | Result |
|---|---|---|---|
| `twice double 3` | `(twice double) 3` | 1st input: the machine `double`; 2nd input: the number `3` | `double (double 3)` = `double 6` = **12** ✅ |
| `twice (double 3)` | `twice 6` | 1st input: the **number** `6` (because `double 3` = 6) | **type error** ❌ — `twice` wanted a machine in its first slot |

Picture `twice` as a box with two slots, labelled on its type `(Nat → Nat) → Nat → Nat`:

```
        [ slot 1: machine ]  [ slot 2: number ]  →  result
twice       double                 3              12     ✓
twice     (double 3)                              error  ✗
            = 6, a number!
```

In the first line, `double` (the machine) goes into the machine slot and `3` goes into the number slot. In the second line, the parentheses make Lean run `double` on `3` *first*, producing the number `6`, and then try to put `6` into the machine slot. A number is not a machine, so Lean refuses with an error that says, roughly, "expected a function `Nat → Nat`, but got a `Nat`".

The underlying distinction is between **a machine** and **what a machine produces**:

- `double` — the machine itself, of type `Nat → Nat`.
- `double 3` — the machine already *used* on 3: the number `6`, of type `Nat`.

`twice` needs the machine, so you give it `double`, not `double 3`. If you really do want to start from `double 3`, give `twice` the machine and the number separately: `twice double (double 3)` = `twice double 6` = `double (double 6)` = **24**.

Parentheses *are* right whenever the thing inside them is still a machine. In Example 6, `twice (twice addOne) 0` works because `twice addOne` — `twice` with only its first slot filled — is still a machine waiting for a number (the "add 2" machine). Likewise `[1, 2, 3].map (adder 10)` works because `adder 10` is a machine. **A good habit: before putting parentheses around something, ask "is this still a machine, or has it already become a number?"**

Catching this kind of mix-up before anything runs is exactly what types are for — a first taste of how type checking catches nonsense (Chapter 9).

> **⭐ Key point.** Functions are values. A higher-order function either **takes** a function (twice, map, composition) or **returns** one (adder, composition again). A function of two inputs is the same as a function that returns a function (currying). The arrow notation records all of this: parentheses on the left mean "takes a machine", arrows chained on the right mean "returns a machine".

This idea — functions as ordinary values that can be passed around — is the heart of functional programming (Chapter 9) and the lambda calculus (Chapter 10), where *everything*, even numbers, will turn out to be a function. It is also why the arrow in *A* → *B* can be nested: *A* → (*B* → *C*) is the type of functions that take an *A* and return a function from *B* to *C*.

> **🔗 Bridge.** Each example here reappears later in a new costume. **twice** is exactly how the λ-calculus represents the number 2 ("apply *f* two times", Chapter 10). **Currying** returns as a law of logic, (*P* ∧ *Q* → *R*) ↔ (*P* → (*Q* → *R*)) (Chapter 3), and as the type isomorphism (*A* × *B* → *C*) ≅ (*A* → *B* → *C*), which mirrors the school-algebra law *c*^(*a*×*b*) = (*c*^*b*)^*a* (Chapter 19). **Composition** is the proof that implication is transitive, "if *P* gives *Q* and *Q* gives *R*, then *P* gives *R*" (Chapter 17), and it is the basic operation of category theory (Chapter 30). And a **function that returns a function** is, under Curry–Howard, a proof of a statement with two "if"s.

> **🧩 Running example.** Higher-order functions make parity tools easy to build from the `isEven` machine of the next section. map(isEven, [1, 2, 3, 4]) = [false, true, false, true]. A "keep only" function called **filter** takes a yes/no machine and a list and keeps the items that get a yes: filter(isEven, [1, 2, 3, 4, 5, 6]) = [2, 4, 6]. And map(double, [1, 2, 3]) = [2, 4, 6] shows that doubling always lands on even numbers — the bijection between numbers and evens from the previous Bridge, seen one list at a time.

### Recursion: defining things in terms of themselves

The natural numbers 0, 1, 2, 3, … have a special structure: every number is either 0, or the "successor" (next number) of some other number. 1 is the successor of 0, 2 is the successor of 1, and so on. We write "the successor of *n*" as *n* + 1 for now (or, more precisely, as succ(*n*); see below).

This structure lets us define a function by saying only two things: what it does on 0, and what it does on the successor of a number, *in terms of what it does on that number*. Here is how a theorem prover defines addition itself:

- **(Equation 1, the base case)** add(*m*, 0) = *m*
- **(Equation 2, the recursive case)** add(*m*, *n* + 1) = add(*m*, *n*) + 1

In words: "adding 0 changes nothing", and "adding one more than *n* gives one more than adding *n*". This is a **recursive definition**: the function being defined, add, appears on *both* sides of Equation 2.

#### Why it looks circular

At first sight Equation 2 seems to define addition using addition, which would be like a dictionary defining "big" as "big". There are actually **two separate worries** hiding in it:

1. **add appears on both sides.** To know add(*m*, *n* + 1), we must already know add(*m*, *n*). Isn't that assuming what we are trying to define?
2. **"+" appears inside the definition of addition.** The equation contains *n* + 1 on the left and "… + 1" on the right. If we are only now defining addition, what is that "+" doing there?

Both worries have precise answers, and understanding them is understanding recursion.

#### Answer to worry 2: the "+ 1" is not the addition being defined

The "+ 1" in Equation 2 is **not** the add function. It is the more primitive operation **successor**, "the next number", which exists *before* addition is defined: it is one of the two basic ways of building a natural number (the other being 0). Writing succ for it, the definition really says:

- add(*m*, 0) = *m*
- add(*m*, succ(*n*)) = succ(add(*m*, *n*))

Now there is no "+" anywhere on the right-hand sides. Everything is built from things we already have: the number *m*, the operation succ, and add *at a smaller input*. (In Lean, `n + 1` in a pattern is just friendly notation for `Nat.succ n`; Chapter 9 shows the definition written with `.succ`.)

Notice also that "+ 1" plays **two different roles** in the original Equation 2:

| Where | What it does |
|---|---|
| Left side: add(*m*, ***n* + 1**) | It is a **pattern**: "this equation is for inputs that are the successor of some number; call that number *n*". It *takes the input apart*. |
| Right side: add(*m*, *n*) ***+ 1*** | It is an **instruction**: "take the result and step to the next number". It *builds the output*. |

So the left side asks "is the second input one more than something?" and, if so, names that something *n*. The right side says what to do with *n*.

#### Answer to worry 1: add on the right is used at a smaller input

Equation 2 does not define add(*m*, *n* + 1) in terms of add(*m*, *n* + 1). It defines it in terms of add(*m*, ***n***) — the same function at a **strictly smaller** second input. The second input goes down by one at each step, and the natural numbers have no infinite descending chains: counting down from any number, you reach 0 after finitely many steps. At 0, Equation 1 gives an answer with no add on the right at all. That is where the process stops.

Watch it compute add(3, 2) step by step. (2 = succ(1) and 1 = succ(0).)

| Step | Expression | Which equation | Why |
|---|---|---|---|
| 1 | add(3, 2) | Eq. 2 with *n* = 1 | 2 is the successor of 1 |
| 2 | add(3, 1) + 1 | Eq. 2 with *n* = 0 | 1 is the successor of 0 |
| 3 | (add(3, 0) + 1) + 1 | Eq. 1 | the second input has reached 0 |
| 4 | (3 + 1) + 1 | — | now only successor steps remain |
| 5 | 5 | — | successor of successor of 3 |

The calls go *down* (2 → 1 → 0), hit the base case, and the "+ 1" steps that were waiting are applied on the way back *up*. Each step is a mechanical lookup: a computer can do it, and so can you with a pencil.

A helpful picture is a **staircase**. Equation 1 says where the bottom step is. Equation 2 says "to stand on step *n* + 1, first stand on step *n*, then climb one more". That instruction is not circular, because it always points to a *lower* step, and the staircase has a bottom.

#### Why both equations are needed, and why they fit together exactly

The definition works because the two equations match the two ways a natural number can be built:

- **Every number is covered.** Any number is either 0 (Equation 1 applies) or the successor of some *n* (Equation 2 applies). There is no third kind of number left undefined.
- **No number is covered twice.** 0 is not a successor, and each successor number comes from exactly one *n*. So exactly one equation applies to each input, and the answer is never ambiguous.
- **The base case is essential.** Without Equation 1, computing add(3, 2) would go 2 → 1 → 0 → and then have nowhere to go. The descent needs a floor.

If any of these failed, the "definition" would not define anything. Lean checks all three automatically: it complains about missing cases, and it checks that each recursive call is on a smaller input (Chapter 9).

#### What genuinely circular definitions look like

Compare with three broken attempts:

| Attempt | What goes wrong |
|---|---|
| bad(*m*, *n*) = bad(*m*, *n*) | No progress: the input never gets smaller, so computing it never ends. It also says nothing: *every* function satisfies it. |
| bad(*m*, *n*) = bad(*m*, *n* + 1) − 1 | The input gets *bigger* at each step: there is no floor in that direction, so it climbs forever. |
| bad(*n*) = bad(*n*) + 1 | Contradiction: no number equals itself plus one, so *no* function satisfies this. |

The real definition avoids all three problems: it makes progress, toward a floor, and exactly one function satisfies it.

#### The recursion is on one input only

Notice that only the **second** input of add shrinks; the first input, *m*, is passed along unchanged, like a passenger. This choice has a visible consequence. add(*n*, 0) = *n* is *immediate* (it is Equation 1). But add(0, *n*) = *n* is **not** immediate: no equation tells you directly what to do when the *first* input is 0. It has to be **proved**, by induction on *n* — that is exactly the example in Chapter 4, and it is why `rfl` proves `n + 0 = n` but not `0 + n = n` in Lean (Chapter 23).

#### Building upward: one recursive definition on top of another

Once addition exists, it can be used to define the next operation, again by recursion on the second input:

- mul(*m*, 0) = 0
- mul(*m*, *n* + 1) = mul(*m*, *n*) + *m*

This time the "+" on the right *is* the addition we defined above — not circular, because addition was finished first. So mul(3, 2) = mul(3, 1) + 3 = (mul(3, 0) + 3) + 3 = (0 + 3) + 3 = 6. Exponentiation can be built on multiplication the same way. Each operation is a layer resting on the one below, and the bottom layer rests only on 0 and successor.

> **⭐ Key point.** A recursive definition is not circular, because (1) the operation it seems to use in the recursive equation (the "+ 1") is a more basic operation, successor, that already exists, and (2) the function is only ever called again on a **smaller** input, so the calls must reach the base case. Two equations — one for 0, one for "the next number after *n*" — match the two ways of building a natural number, so every input gets exactly one answer.

Recursion is how almost everything about numbers is defined in a theorem prover — including addition itself, which is why the Natural Number Game starts there.

> **🔗 Bridge.** Recursion (defining) and induction (proving, Chapter 4) look like two different techniques. In dependent type theory (Chapter 22) they turn out to be *the very same thing*. This is one of the most beautiful unifications in the whole story.

> **🧩 Running example.** Here is parity defined by recursion, the way a theorem prover would define it:
>
> - isEven(0) = true
> - isEven(*n* + 1) = not isEven(*n*)
>
> So isEven(3) = not isEven(2) = not not isEven(1) = not not not isEven(0) = not not not true = false. In Chapter 4 we will *prove* "every number is even or odd" by induction, and its proof will have exactly this shape: a case for 0, and a case for *n* + 1 that flips the answer for *n*.

---

## Chapter 3. Logic I: propositions and connectives

### Propositions

A **proposition** is a statement that is either true or false (at least in classical logic — we will revisit this). "7 is odd" is a proposition (true). "7 is even" is a proposition (false). "Close the door" is not a proposition; neither is "*x* + 1", which is a number, not a claim.

We use letters *P*, *Q*, *R* to stand for arbitrary propositions, just as algebra uses *x* and *y* for arbitrary numbers.

### The connectives

Compound propositions are built from simpler ones using **connectives**:

| Symbol | Name | Read as | True when… |
|---|---|---|---|
| ¬*P* | negation | "not *P*" | *P* is false |
| *P* ∧ *Q* | conjunction | "*P* and *Q*" | both are true |
| *P* ∨ *Q* | disjunction | "*P* or *Q*" | at least one is true |
| *P* → *Q* | implication | "if *P* then *Q*" | *P* is false, or *Q* is true |
| *P* ↔ *Q* | biconditional | "*P* if and only if *Q*" | both have the same truth value |
| ⊤ | truth | "true" | always |
| ⊥ | falsity | "false" / "absurd" | never |

### Truth tables

The classical meaning of each connective can be given by a **truth table** listing every combination of truth values:

| *P* | *Q* | *P* ∧ *Q* | *P* ∨ *Q* | *P* → *Q* |
|---|---|---|---|---|
| T | T | T | T | T |
| T | F | F | T | F |
| F | T | F | T | T |
| F | F | F | F | T |

### The strange case of implication

The last column surprises everyone. Why is "if *P* then *Q*" true when *P* is false? Consider the promise "if it rains, I will bring an umbrella". The only way to *break* that promise is for it to rain and for me to not bring an umbrella. If it does not rain, I have not broken the promise, whatever I do. Classical logic treats "not broken" as "true". This is called **material implication**, and it is the classical reading of →.

There is a second, deeper way to read implication, which will matter enormously later:

> **⭐ Key point.** *P* → *Q* can be read as "**given a proof of *P*, I can produce a proof of *Q*.**" On this reading an implication is a *method* — a transformation of proofs. This is the intuitionistic reading (Chapter 15), and under Curry–Howard it is literally a *function* (Chapter 17). The arrow in *P* → *Q* and the arrow in *f* : *A* → *B* are the same arrow.

### Tautologies and equivalences

A **tautology** is a compound proposition that is true no matter what truth values its parts have. Examples:

- *P* → *P*
- (*P* ∧ *Q*) → *P*
- *P* ∨ ¬*P* — the **Law of Excluded Middle** (LEM). Remember this one; it is the dividing line between classical and intuitionistic logic.
- ¬¬*P* → *P* — **double negation elimination** (DNE). Also classical-only.

Two propositions are **logically equivalent** if they have the same truth table. Some important equivalences:

- **De Morgan's laws:** ¬(*P* ∧ *Q*) ≡ ¬*P* ∨ ¬*Q*, and ¬(*P* ∨ *Q*) ≡ ¬*P* ∧ ¬*Q*.
- **Contrapositive:** *P* → *Q* ≡ ¬*Q* → ¬*P*.
- **Implication as disjunction:** *P* → *Q* ≡ ¬*P* ∨ *Q*.
- **Currying:** (*P* ∧ *Q*) → *R* ≡ *P* → (*Q* → *R*).

> **🔗 Bridge.** Watch the equivalences carefully, because some of them **survive** in intuitionistic logic and some **do not**. Of the five above, currying and the second De Morgan law survive completely; the other three survive in one direction only. The failing directions — "¬(*P* ∧ *Q*) gives ¬*P* ∨ ¬*Q*", "¬*Q* → ¬*P* gives *P* → *Q*", and "*P* → *Q* gives ¬*P* ∨ *Q*" — all need excluded middle. Currying survives because it is, under Curry–Howard, an *isomorphism of types* — one of the cleanest isomorphisms in the subject (Chapter 19).

> **🧩 Running example.** Our statement uses ∨: "*n* is even **or** *n* is odd". There is a companion statement using ∧ and ¬: "no number is **both** even and odd", ¬(Even(*n*) ∧ Odd(*n*)). The first will need real work (induction) and will turn out to *carry information* — it tells you which case holds. The second is a negation, proved by "assume both, derive a contradiction", which is valid in every logic. That asymmetry between the ∨-statement and the ¬∧-statement is the classical/intuitionistic fault line in miniature.

### Negation as implication of absurdity

A very useful definition, standard in type theory: **¬*P* means *P* → ⊥.** "Not *P*" means "if *P* were true, we could derive an absurdity." With this definition, negation is not a separate primitive; it is a special case of implication. This choice is made in Lean (`Not p` is defined as `p → False`).

> **⚖️ Why this choice?** Defining ¬*P* as *P* → ⊥ means that we need rules only for →, ∧, ∨, ⊥ (and quantifiers). Fewer primitives means fewer rules to trust and fewer cases to handle in every proof about the logic. Minimalism of primitives is a recurring design value in foundations — and especially in proof assistants, whose trusted "kernel" should be as small as possible (Chapter 27).

---

## Chapter 4. Logic II: quantifiers, predicates, and proof

### Predicates

Propositional logic treats "7 is odd" as an indivisible unit. But we often want to talk about *which* things have a property. A **predicate** is a proposition with a hole in it: "*x* is odd" is a predicate; plugging in 7 gives a proposition. We write Odd(*x*).

A predicate is a function from things to propositions. In type theory this is taken literally: `Odd : Nat → Prop`.

### The quantifiers

Two symbols let us talk about *all* or *some* values of a variable:

- **∀*x*, *P*(*x*)** — "for all *x*, *P*(*x*)" (the universal quantifier).
- **∃*x*, *P*(*x*)** — "there exists an *x* such that *P*(*x*)" (the existential quantifier).

Usually we say *where* *x* ranges: ∀*n* ∈ ℕ, *n* + 0 = *n*. In type theory this becomes ∀ *n* : ℕ, and the "∈ ℕ" versus ": ℕ" difference is one of the key contrasts between set theory and type theory (Chapter 25).

### Order of quantifiers matters

Compare:

- ∀*x*, ∃*y*, *y* > *x* — "for every number there is a bigger one" (true for whole numbers).
- ∃*y*, ∀*x*, *y* > *x* — "there is a number bigger than every number" (false).

The only difference is the order. This is exactly the "every student read a book" ambiguity of Chapter 1, now made precise.

### Negating quantifiers

- ¬(∀*x*, *P*(*x*)) is classically equivalent to ∃*x*, ¬*P*(*x*): "not everything is red" means "something is not red".
- ¬(∃*x*, *P*(*x*)) is equivalent to ∀*x*, ¬*P*(*x*): "nothing is red" means "everything is not red".

The second equivalence holds in intuitionistic logic too. The first holds only in one direction intuitionistically: from ∃*x*, ¬*P*(*x*) you can conclude ¬∀*x*, *P*(*x*), but **not** the reverse. Knowing that "not everything is red" does not hand you a particular non-red object. This asymmetry is the essence of constructive mathematics.

> **⭐ Key point.** A classical proof of "∃*x*, *P*(*x*)" may only show that "no *x* works" is impossible, without telling you *which* *x* works. An intuitionistic proof of ∃ must provide the actual *x* (a "witness"). Keep this in mind; it is the reason intuitionistic logic matters for computation.

### Proof techniques

Here are the standard techniques, each of which reappears later as an inference rule of formal logic and then as a construct in a theorem prover. Each one comes with a short worked example. The examples use only addition and multiplication, and the definitions from the running example:

- *n* is **even** if *n* = *m* + *m* for some whole number *m* (equivalently *n* = 2*m*);
- *n* is **odd** if *n* = *m* + *m* + 1 for some *m* (equivalently *n* = 2*m* + 1).

A useful way to organize the techniques: **look at the shape of what you have to prove**, and the shape tells you how to start.

#### Direct proof (proving "if *P* then *Q*")

**Recipe.** To prove *P* → *Q*: assume *P* is true, and use it to show *Q*.

**Example.** *If n is even, then n + 2 is even.*

1. Assume *n* is even. So *n* = *m* + *m* for some *m*.
2. Then *n* + 2 = *m* + *m* + 2 = (*m* + 1) + (*m* + 1).
3. That is "something plus itself", with the something being *m* + 1. So *n* + 2 is even. ∎

(The symbol ∎ marks the end of a proof.) Another example is the "sum of two evens is even" proof in Chapter 1. In Lean, the `intro` tactic does the "assume *P*" step.

#### Proof of a universal (proving "for all *x*")

**Recipe.** To prove ∀*x*, *P*(*x*): let *x* be **arbitrary** — a number you know nothing special about — and prove *P*(*x*). Because you used nothing special about *x*, the same argument works for every *x*.

**Example.** *For every number n, n + n is even.*

1. Let *n* be any number. We assume nothing about it: not that it is small, not that it is even.
2. *n* + *n* is "something plus itself" with the something being *n* itself. So *n* + *n* is even. ∎

The point to notice is what we did *not* do: we did not check *n* = 0, 1, 2, … one by one (that would never finish). One argument about an arbitrary *n* covers them all. In Lean this is also `intro`. (That the same tactic handles both → and ∀ is not a coincidence: in dependent type theory → is a special case of ∀; see Chapter 20.)

#### Proof of an existential (proving "there exists")

**Recipe.** To prove ∃*x*, *P*(*x*): name one specific *x* that works (the **witness**), and check that it has property *P*.

**Example.** *There is an even number between 7 and 10.*

1. Witness: 8.
2. Check: 7 < 8 < 10, and 8 = 4 + 4, so 8 is even. ∎

One witness is enough; we did not need to mention that 10 is excluded or that 8 is the only one. In Lean: `exact ⟨8, proof⟩` or the `use 8` tactic.

#### Proof by cases (using "*P* or *Q*")

**Recipe.** If you know *P* ∨ *Q* but not which one, prove your goal twice: once assuming *P*, once assuming *Q*. Since one of them must hold, the goal holds either way.

**Example.** *For every n, the product n × (n + 1) is even.* (So 3 × 4 = 12, 6 × 7 = 42, … are all even.)

We know from the running example that every *n* is even or odd. So split into two cases:

- **Case 1: *n* is even**, say *n* = 2*m*. Then *n* × (*n* + 1) = 2*m* × (*n* + 1) = 2 × (*m* × (*n* + 1)): two times a whole number, so even.
- **Case 2: *n* is odd**, say *n* = 2*m* + 1. Then *n* + 1 = 2*m* + 2 = 2(*m* + 1), so *n* × (*n* + 1) = 2 × (*n* × (*m* + 1)): even again.

Both cases give "even", so the product is always even. ∎

In Lean: `cases` or `rcases` on the proof of *P* ∨ *Q*.

#### Proof by contradiction (proving *P* by refuting "not *P*")

This technique needs a few symbols. Here they are first, in plain words:

| Symbol | Read as | Meaning |
|---|---|---|
| *P* | "P" | the statement you want to prove |
| ¬*P* | "not *P*" | the statement that *P* is false |
| ⊥ | "contradiction" (also "absurd", "falsity", "bottom") | a statement that can never be true, such as "5 is both even and odd" or "0 = 1"; reaching ⊥ means the assumptions you made cannot all be true |
| *A* → ⊥ | "*A* leads to a contradiction" | if *A* were true we could derive ⊥; so *A* must be false |
| ¬¬*P* | "not not *P*" | "it is false that *P* is false" |

**Recipe.** To prove *P*:

1. **Assume ¬*P*** — suppose, for the sake of argument, that *P* is false.
2. **Derive ⊥** — reason from that assumption until you reach something impossible.
3. **Conclude *P*** — the assumption ¬*P* led to an impossibility, so it was wrong, so *P* is true.

In the rule notation of Chapter 13, where the bracketed assumption is used up by the rule:

```
   [¬P]          "assume not P"
    ⋮            "reason…"
    ⊥            "…until you reach a contradiction"
  ─────
    P            "then conclude P"
```

**Example.** *If n × n is even, then n is even.*

1. Assume *n* × *n* is even (we are proving an "if… then", so we start as in a direct proof).
2. **Assume ¬(*n* is even)** — suppose *n* is *not* even.
3. Every number is even or odd, so *n* must be odd: *n* = 2*m* + 1.
4. Then *n* × *n* = (2*m* + 1) × (2*m* + 1) = 4*m*² + 4*m* + 1 = 2(2*m*² + 2*m*) + 1, which is odd.
5. Now *n* × *n* is both even (step 1) and odd (step 4). No number is both (proved just below): **that is ⊥**.
6. So the assumption in step 2 was false. Therefore *n* is even. ∎

Step 6 is the classical move: from "¬*P* leads to ⊥" (that is, ¬¬*P*) we jumped to *P*. In general that jump needs the Law of Excluded Middle. In this particular example the jump is harmless even constructively, because whether a number is even can always be checked (parity is *decidable*, Chapter 16) — but for statements that cannot be checked mechanically, the jump is genuinely classical. In Lean: the `by_contra` tactic (from Mathlib) or `Classical.byContradiction`.

#### Proof of a negation (proving "not *P*")

**Recipe.** To prove ¬*P*: **assume *P*** and derive ⊥. Then conclude ¬*P*.

Notice the difference from the previous technique: here we assume the **positive** statement *P* and conclude the **negative** ¬*P*. Because ¬*P* is *defined* as *P* → ⊥ ("*P* leads to a contradiction"), this is just a direct proof of an implication: assume *P*, reach ⊥. No special principle is needed, and it is valid in every logic, including intuitionistic logic.

**Example.** *√2 is not a fraction.* (That is, ¬(√2 = *a*/*b* for whole numbers *a*, *b*).) This is the most famous "proof by contradiction" in history — and it is actually a proof of a **negation**.

1. **Assume** √2 = *a*/*b*, with the fraction in lowest terms (*a* and *b* not both even).
2. Squaring: 2 = *a*²/*b*², so *a*² = 2*b*². So *a*² is even.
3. By the previous example (if *n* × *n* is even, *n* is even), *a* is even: *a* = 2*c*.
4. Then 4*c*² = 2*b*², so *b*² = 2*c*², so *b*² is even, so *b* is even too.
5. Both *a* and *b* are even — but we chose them not both even. **⊥.**
6. So the assumption was false: √2 is not a fraction. ∎

A simpler example: *no number is both even and odd*, ¬(Even *n* ∧ Odd *n*). Assume *n* = *a* + *a* and *n* = *b* + *b* + 1. Then *n* would leave remainder 0 *and* remainder 1 when divided by 2 — impossible, ⊥. So it is not both. ∎

> **⭐ Key point.** "Assume *P*, get a contradiction, so ¬*P*" (proof of a negation) is fine in every logic. "Assume ¬*P*, get a contradiction, so *P*" (proof by contradiction proper) requires classical logic in general. Mathematicians call both "proof by contradiction", which hides one of the most important distinctions in logic. **Test:** look at the conclusion. If it starts with ¬, it is a proof of a negation; if it is positive, it is proof by contradiction.

#### Summary: the shape of the goal picks the technique

| You want to prove… | Technique | First move | Lean |
|---|---|---|---|
| *P* → *Q* | direct proof | assume *P* | `intro hp` |
| ∀*x*, *P*(*x*) | universal | let *x* be arbitrary | `intro x` |
| ∃*x*, *P*(*x*) | existential | give a witness | `use w` / `exact ⟨w, _⟩` |
| anything, knowing *P* ∨ *Q* | cases | split into case *P* and case *Q* | `cases h` / `rcases h` |
| *P* (positive) | contradiction (classical) | assume ¬*P*, aim for ⊥ | `by_contra h` |
| ¬*P* | proof of a negation | assume *P*, aim for ⊥ | `intro hp` |
| ∀*n* ∈ ℕ, *P*(*n*) | induction (next) | prove *P*(0), then *P*(*n*) → *P*(*n* + 1) | `induction n` |

Notice the "proof of a negation" row uses `intro`, the same as a direct proof — because ¬*P* *is* the implication *P* → ⊥.

**Mathematical induction.** To prove ∀*n* ∈ ℕ, *P*(*n*):

1. **Base case:** prove *P*(0).
2. **Inductive step:** prove that for every *n*, *P*(*n*) → *P*(*n* + 1).

Then *P* holds for every natural number: *P*(0) gives *P*(1) gives *P*(2) gives … forever. Example: prove 0 + *n* = *n* for all *n* (remember, addition was defined by recursion on the *second* argument, so this is not immediate):

- Base: 0 + 0 = 0 by the first defining equation.
- Step: assume 0 + *n* = *n*. Then 0 + (*n* + 1) = (0 + *n*) + 1 by the second defining equation, = *n* + 1 by the assumption.

In Lean 4:

```lean
-- syntax: `theorem name (n : Nat) : statement := proof` is like `def`, but the "type"
--   after the colon is a statement, and the body is its proof.
-- syntax: `by` switches to tactic mode: the proof is a list of commands (tactics).
theorem my_zero_add (n : Nat) : 0 + n = n := by
  -- syntax: `induction n with` starts a proof by induction on n; one `| case =>` line follows
  --   for each way of building a natural number (zero, and succ = "next").
  induction n with
  -- syntax: `rfl` ("reflexivity") proves a = a, after computing both sides.
  | zero => rfl                         -- 0 + 0 = 0 holds by computation
  -- syntax: `succ k ih` names the pieces: k is the previous number, ih the induction hypothesis.
  -- syntax: `rw [e₁, e₂]` rewrites the goal with the equations e₁, then e₂.
  --   `Nat.add_succ` is the library fact named add_succ inside the `Nat` namespace.
  | succ k ih => rw [Nat.add_succ, ih]  -- use the defining equation, then the hypothesis
```

#### The template, and how to use it

Every induction proof has the same three parts. It helps to write them out explicitly every time:

1. **State *P*(*n*)** precisely: what exactly is being claimed for the number *n*?
2. **Base case:** check *P*(0) directly.
3. **Inductive step:** let *n* be arbitrary, **assume *P*(*n*)** (this assumption is called the **induction hypothesis**, often abbreviated IH), and use it to prove *P*(*n* + 1).

The trick in almost every step is the same: **find *P*(*n*) hiding inside *P*(*n* + 1)**, replace it using the induction hypothesis, and tidy up what is left. The examples below all follow this pattern.

#### Example 1: adding up odd numbers gives square numbers

Look at the pattern first:

| *n* | sum of the first *n* odd numbers | total | *n* × *n* |
|---|---|---|---|
| 1 | 1 | 1 | 1 |
| 2 | 1 + 3 | 4 | 4 |
| 3 | 1 + 3 + 5 | 9 | 9 |
| 4 | 1 + 3 + 5 + 7 | 16 | 16 |

Checking four rows is evidence, not proof: the pattern could break at row 1,000. Induction proves it for **every** row at once.

- **Claim *P*(*n*):** 1 + 3 + 5 + … + (2*n* − 1) = *n* × *n*. (The *n*-th odd number is 2*n* − 1. For *n* = 0 the sum is empty, which counts as 0.)
- **Base case *P*(0):** the empty sum is 0, and 0 × 0 = 0. ✓
- **Inductive step.** Assume *P*(*n*): the first *n* odd numbers add up to *n* × *n*. The sum of the first *n* + 1 odd numbers is the same sum *plus one more odd number*, the (*n* + 1)-th, which is 2*n* + 1:


| | Expression | Why |
|---|---|---|
| | (1 + 3 + … + (2*n* − 1)) + (2*n* + 1) | the first *n* + 1 odd numbers |
| = | *n* × *n* + (2*n* + 1) | **by the IH**: the bracket is the sum of the first *n* |
| = | (*n* + 1) × (*n* + 1) | multiply out (*n* + 1) × (*n* + 1) = *n* × *n* + 2*n* + 1 ✓ ∎ |

The picture explains *why*: a square of side *n* grows into a square of side *n* + 1 by adding an L-shaped border of *n* + *n* + 1 = 2*n* + 1 squares.

```
n = 3:  ■ ■ ■ □       ■ = the old 3 × 3 square (9)
        ■ ■ ■ □       □ = the new L-shaped border:
        ■ ■ ■ □           3 + 3 + 1 = 7 squares
        □ □ □ □       total 9 + 7 = 16 = 4 × 4
```

That "old shape plus a new layer" picture is what an inductive step usually looks like.

#### Example 2: Gauss's sum 0 + 1 + 2 + … + *n*

- **Claim *P*(*n*):** 2 × (0 + 1 + … + *n*) = *n* × (*n* + 1). (Stating it with "2 ×" on the left avoids dividing by 2. So 0 + 1 + … + 100 = 100 × 101 / 2 = 5050.)
- **Base case *P*(0):** 2 × 0 = 0 and 0 × 1 = 0. ✓
- **Inductive step.** Assume 2 × (0 + … + *n*) = *n* × (*n* + 1). Then


| | Expression | Why |
|---|---|---|
| | 2 × (0 + … + *n* + (*n* + 1)) | the claim for *n* + 1 |
| = | 2 × (0 + … + *n*) + 2 × (*n* + 1) | split off the last term |
| = | *n* × (*n* + 1) + 2 × (*n* + 1) | **by the IH** |
| = | (*n* + 2) × (*n* + 1) | (*n* + 1) appears in both parts; collect it |
| = | (*n* + 1) × ((*n* + 1) + 1) | reorder: this is exactly *P*(*n* + 1) ✓ ∎ |

Again: the sum up to *n* + 1 *contains* the sum up to *n*; the IH replaces it.

#### Example 3: an inequality — doubling outgrows counting

- **Claim *P*(*n*):** 2ⁿ ≥ *n* + 1. (2ⁿ means 2 multiplied by itself *n* times, with 2⁰ = 1. So 1 ≥ 1, 2 ≥ 2, 4 ≥ 3, 8 ≥ 4, …)
- **Base case *P*(0):** 2⁰ = 1 ≥ 0 + 1 = 1. ✓
- **Inductive step.** Assume 2ⁿ ≥ *n* + 1. Then


| | Expression | Why |
|---|---|---|
| | 2ⁿ⁺¹ | the left side of *P*(*n* + 1) |
| = | 2 × 2ⁿ | one more factor of 2 |
| ≥ | 2 × (*n* + 1) | **by the IH** (doubling both sides keeps ≥) |
| = | *n* + 1 + *n* + 1 | multiply out |
| ≥ | *n* + 2 | throw away the extra *n* ✓ ∎ |

The new ingredient: induction works for **inequalities** as well as equations. In the step we did not need an exact match, only "at least as big", and we were allowed to throw away the extra *n* at the end.

#### Example 4: divisibility — 4ⁿ − 1 is always a multiple of 3

Check: 4⁰ − 1 = 0, 4¹ − 1 = 3, 4² − 1 = 15, 4³ − 1 = 63 — all multiples of 3.

- **Claim *P*(*n*):** 4ⁿ − 1 = 3 × *k* for some whole number *k*.
- **Base case *P*(0):** 4⁰ − 1 = 0 = 3 × 0. ✓
- **Inductive step.** Assume 4ⁿ − 1 = 3*k*. Then


| | Expression | Why |
|---|---|---|
| | 4ⁿ⁺¹ − 1 | the claim for *n* + 1 |
| = | 4 × 4ⁿ − 1 | one more factor of 4 |
| = | 4 × (4ⁿ − 1) + 3 | rearrange on purpose, to make 4ⁿ − 1 appear (check: 4 × 4ⁿ − 4 + 3) |
| = | 4 × 3*k* + 3 | **by the IH** |
| = | 3 × (4*k* + 1) | a multiple of 3, with new witness 4*k* + 1 ✓ ∎ |

The trick here was the middle line: we had to **rearrange on purpose** until the expression from the IH (4ⁿ − 1) appeared. That is a common move. Notice also that the IH was an *existential* ("for some *k*"), and in the step we produced a new witness, 4*k* + 1 — just like the existential proofs earlier in this chapter.

#### Example 5: induction about a program

Induction proves facts about recursive programs, not just formulas. Take isEven from Chapter 2 (isEven(0) = true, isEven(*n* + 1) = not isEven(*n*)).

- **Claim *P*(*n*):** isEven(*n* + *n*) = true. ("The program says yes to every double.")
- **Base case *P*(0):** isEven(0 + 0) = isEven(0) = true. ✓
- **Inductive step.** Assume isEven(*n* + *n*) = true. Now (*n* + 1) + (*n* + 1) = (*n* + *n*) + 2, so


| | Expression | Why |
|---|---|---|
| | isEven((*n* + *n*) + 2) | the claim for *n* + 1 |
| = | not isEven((*n* + *n*) + 1) | definition of isEven (second equation) |
| = | not not isEven(*n* + *n*) | definition again |
| = | isEven(*n* + *n*) | "not not" cancels for true/false |
| = | true | **by the IH** ✓ ∎ |

The step peeled off **two** layers of the recursion (because *n* + *n* grows by 2 when *n* grows by 1). Proofs about recursive programs are usually inductions that follow the program's own recursion.

#### Example 6: why the base case matters — a "proof" that *n* = *n* + 1

Here is an inductive step that works perfectly:

- *Step:* assume *n* = *n* + 1. Add 1 to both sides: *n* + 1 = *n* + 2. So *P*(*n*) → *P*(*n* + 1). ✓

So the dominoes are lined up so that each one would knock over the next. But the base case *P*(0) says 0 = 1, which is false: **the first domino never falls**, so nothing follows. A correct step with no base case proves nothing.

#### Example 7: why the step must work for *every* n — "all horses are the same colour"

A famous fake proof:

- *Claim:* in any group of *n* horses (*n* ≥ 1), all horses have the same colour.
- *Base:* a group of 1 horse — trivially all one colour. ✓
- *"Step":* take a group of *n* + 1 horses. Remove the first: the remaining *n* are one colour (IH). Remove the last instead: those *n* are one colour (IH). The two groups overlap, so all *n* + 1 share one colour.

Where is the error? The step fails at exactly one place: going **from 1 horse to 2**. With 2 horses, "remove the first" leaves {horse 2} and "remove the last" leaves {horse 1}. These groups **do not overlap**, so nothing links their colours. The step must be valid for *every* *n* — including the smallest — and here it breaks at *n* = 1, so the chain of dominoes is broken right after the first. A theorem prover would catch this immediately: it would demand a justification for the overlap that does not exist when *n* = 1.

> **⭐ Key point.** Induction needs **both** parts: a base case that is actually true (Example 6), and a step that works for **every** *n*, including the smallest ones (Example 7). In the step, the work is always to locate *P*(*n*) inside *P*(*n* + 1) — sometimes by splitting off the last term of a sum (Examples 1 and 2), sometimes by factoring (Example 3), sometimes by deliberately rearranging (Example 4), sometimes by unfolding a program's definition (Example 5).

#### Two of these examples in Lean

```lean
-- (this block uses `ring`, so it assumes `import Mathlib`)

-- the sum of the first n odd numbers, defined by recursion
def sumOdds : Nat → Nat
  | 0     => 0
  | n + 1 => sumOdds n + (2 * n + 1)

-- Example 1
theorem sumOdds_eq (n : Nat) : sumOdds n = n * n := by
  induction n with
  | zero => rfl                    -- base case: sumOdds 0 = 0 = 0 * 0
  | succ k ih =>
    simp only [sumOdds, ih]        -- unfold one step, then replace sumOdds k using the IH
    ring                           -- k * k + (2 * k + 1) = (k + 1) * (k + 1)

def isEven : Nat → Bool
  | 0     => true
  | n + 1 => !isEven n

-- Example 5
theorem isEven_double (n : Nat) : isEven (n + n) = true := by
  induction n with
  | zero => rfl                    -- isEven 0 = true
  | succ k ih =>
    -- syntax: `have name : statement := proof` proves a helper fact and names it.
    have h : k + 1 + (k + 1) = (k + k) + 1 + 1 := by omega
    rw [h]                         -- goal: isEven (k + k + 1 + 1) = true
    simp [isEven, ih]              -- unfold twice, cancel the two `!`, use the IH
```

In both proofs, the `succ` case does exactly what the paper proof did: unfold one step of the recursion, use the induction hypothesis `ih`, and finish with algebra or simplification.

> **🔗 Bridge.** Look at the shape of an induction proof: a case for 0, and a case for *n* + 1 that may use the result for *n*. Now look back at the recursive definition of addition in Chapter 2: a case for 0, and a case for *n* + 1 that may use the result for *n*. Same shape. Chapter 22 shows they are literally the same operation — the *recursor* of the natural numbers — applied in one case to produce numbers and in the other to produce proofs.

> **🧩 Running example.** **Theorem.** For every natural number *n*, *n* is even or *n* is odd. (Even(*n*) means *n* = *m* + *m* for some *m*; Odd(*n*) means *n* = *m* + *m* + 1 for some *m*.)
>
> - **Base case:** 0 = 0 + 0, so 0 is even.
> - **Inductive step:** assume *n* is even or odd. *Case even:* *n* = *m* + *m*, so *n* + 1 = *m* + *m* + 1 is odd. *Case odd:* *n* = *m* + *m* + 1, so *n* + 1 = (*m* + 1) + (*m* + 1) is even.
>
> Compare with isEven from Chapter 2: base case "true/even", step "flip". The proof and the program have the same skeleton. This is the first sighting of the identity "induction = recursion" that Chapter 22 makes exact.

### Strong induction and well-foundedness

Variants of induction let the step use *all* earlier cases, not just the previous one (strong induction), or work on structures other than numbers — lists, trees, formulas — as long as there is no infinite descending chain (well-founded induction). In theorem provers, every inductively defined type comes with its own induction principle automatically. This is why provers lean so heavily on inductive definitions.

### Summary of Part I

You now have the toolkit every later layer assumes: variables and substitution; functions, composition, and bijections; propositions and connectives; predicates and quantifiers; and the main proof techniques, including induction. You have also been warned of a fault line — excluded middle and proof by contradiction — that will split logic in two in Part IV.

> **🔗 Bridge.** Part I treated "proof" informally: a convincing argument written for humans. The rest of the document makes *two different* precise versions of mathematical objects (sets, then types) and *one* precise version of proof (formal deductions), and then reveals that, in type theory, the objects and the proofs are made of the same stuff.

> **🧩 Running example.** So far our running example is an English sentence plus an English proof. Watch what each coming layer does to it: set theory turns "even" into a *set* (Chapter 5); the λ-calculus turns parity into a *program* (Chapter 10); formal logic turns the proof into a *derivation tree* (Chapter 13); Curry–Howard turns that tree into a *program that computes halves* (Chapter 17); and dependent type theory turns "even" into a *type* (Chapter 20).

---

# Part II — Set Theory

## Chapter 5. Naive set theory

### What is a set?

A **set** is a collection of things, considered as a single object. The things in it are its **elements** or **members**. We write *x* ∈ *S* for "*x* is an element of *S*" and *x* ∉ *S* for "*x* is not".

Sets can be described by listing: {1, 2, 3}. Or by a property: {*n* ∈ ℕ | *n* is even}, read "the set of natural numbers *n* such that *n* is even". The second form is called **set-builder notation** or **comprehension**, and it will cause trouble in Chapter 7.

Two principles define what sets *are*:

- **Extensionality:** two sets are equal exactly when they have the same elements. So {1, 2} = {2, 1} = {1, 1, 2}. Order and repetition do not matter. A set is *nothing but* its membership.
- **Comprehension (naive):** for any property, there is a set of exactly the things having that property.

> **⭐ Key point.** In set theory, the single fundamental relation is membership, ∈. *Everything else* — numbers, pairs, functions, equality of structures — will be defined in terms of ∈. This radical economy is the great strength of set theory, and also the source of many of its oddities.

### Operations on sets

- **Subset:** *A* ⊆ *B* means every element of *A* is an element of *B*.
- **Union:** *A* ∪ *B* = {*x* | *x* ∈ *A* ∨ *x* ∈ *B*}.
- **Intersection:** *A* ∩ *B* = {*x* | *x* ∈ *A* ∧ *x* ∈ *B*}.
- **Difference:** *A* \ *B* = {*x* | *x* ∈ *A* ∧ *x* ∉ *B*}.
- **Empty set:** ∅, the set with no elements. By extensionality there is only one.
- **Power set:** 𝒫(*A*), the set of all subsets of *A*. If *A* = {1, 2}, then 𝒫(*A*) = {∅, {1}, {2}, {1, 2}}.

Notice that ∪ corresponds to ∨, ∩ corresponds to ∧, and complement corresponds to ¬. The algebra of sets mirrors the algebra of propositions. This is our first glimpse of a correspondence between a logic and a mathematical structure — a theme that will grow until it becomes Curry–Howard.

> **🔗 Bridge.** The match "set operations ↔ logical connectives" is an instance of a general pattern: **logics have algebraic models**. Classical logic corresponds to *Boolean algebras* (like the power set of a set under ∪, ∩, complement). Intuitionistic logic corresponds to *Heyting algebras* (like the open sets of a space). Chapter 15 uses this to *see* why excluded middle fails intuitionistically.

> **🧩 Running example.** Let *E* = {*n* ∈ ℕ | *n* is even} and *O* = {*n* ∈ ℕ | *n* is odd}. Our theorem becomes a statement about sets: ***E* ∪ *O* = ℕ** (every number is in one of them, i.e. "even ∨ odd"), and its companion becomes ***E* ∩ *O* = ∅** ("not both", ¬(even ∧ odd)). In the Boolean algebra 𝒫(ℕ), *O* is exactly the complement of *E*. The logical statement and the set statement are the same fact read in two languages.

### Ordered pairs and the Cartesian product

Sets are unordered, but mathematics needs order: the point (3, 5) is not the point (5, 3). The **ordered pair** (*a*, *b*) must satisfy one rule: (*a*, *b*) = (*c*, *d*) exactly when *a* = *c* and *b* = *d*.

How do you build an ordered thing out of unordered sets? Kazimierz Kuratowski's 1921 trick:

  (*a*, *b*) := {{*a*}, {*a*, *b*}}

You can check that this satisfies the rule. It works — but notice that it is a **coding**. Nobody believes that the point (3, 5) "really is" the set {{3}, {3, 5}}. It is a convenient representation that has the right behaviour.

The **Cartesian product** *A* × *B* is the set of all pairs (*a*, *b*) with *a* ∈ *A* and *b* ∈ *B*.

### Relations and functions as sets

A **relation** from *A* to *B* is any subset of *A* × *B*. For example, "less than" on numbers is the set of all pairs (*m*, *n*) with *m* < *n*.

A **function** *f* : *A* → *B* is, in set theory, a relation in which each *a* ∈ *A* is paired with *exactly one* *b* ∈ *B*. So a function is *its graph*: the set of all input–output pairs.

> **⚖️ Why this choice?** Defining a function as a set of pairs makes functions into ordinary sets, so no new primitive is needed. The cost: a set-theoretic function is a *table*, not a *rule*. It does not "compute" anything; it just records which output goes with which input. Type theory makes the opposite choice — functions are primitive, and are given by *rules* (λ-terms) that compute. This one decision ripples through everything: it is why proofs in type theory can be run as programs, and why set theory can comfortably talk about functions nobody could ever compute.

### Equivalence relations and quotients

An **equivalence relation** ∼ on *A* is a relation that is:

- reflexive: *a* ∼ *a*;
- symmetric: *a* ∼ *b* implies *b* ∼ *a*;
- transitive: *a* ∼ *b* and *b* ∼ *c* imply *a* ∼ *c*.

It describes a notion of "sameness in some respect". "Has the same remainder when divided by 12" is an equivalence relation on whole numbers (it is how clocks work). The **equivalence class** of *a* is the set of everything equivalent to it. The **quotient** *A*/∼ is the set of equivalence classes — the result of "gluing together" equivalent things. Clock arithmetic is ℤ/∼ where *a* ∼ *b* means 12 divides *a* − *b*.

Quotients are how mathematics builds new objects: fractions are pairs of integers quotiented by (*a*, *b*) ∼ (*c*, *d*) when *ad* = *bc* (so 1/2 = 2/4). Real numbers can be built as a quotient of sequences of fractions.

> **🔗 Bridge.** Quotients are effortless in set theory (equivalence classes are just sets) but historically awkward in type theory. Lean adds a special built-in `Quot` construction and an axiom (`Quot.sound`) precisely to make quotients work (Chapter 24). Homotopy type theory handles them via "higher inductive types" (Chapter 31). Watching how each foundation copes with quotients is a good test of its design.

> **🧩 Running example.** Parity *is* a quotient. Define *a* ∼ *b* when *a* and *b* have the same parity (equivalently, 2 divides *a* − *b*). This is an equivalence relation with exactly two classes, *E* and *O*, and the quotient ℕ/∼ is a two-element set {*E*, *O*} — "clock arithmetic with a clock of size 2". Our theorem says every number lands in one of the classes; the companion says the classes do not overlap. In Lean, this quotient is the type `ZMod 2` (in Mathlib), and the map ℕ → ZMod 2 sends *n* to its parity.

### Orders

A **partial order** ≤ is reflexive, transitive, and **antisymmetric** (*a* ≤ *b* and *b* ≤ *a* imply *a* = *b*). The subset relation ⊆ is a partial order. A **total order** additionally compares any two elements (*a* ≤ *b* or *b* ≤ *a*), like ≤ on numbers. A **well-order** is a total order in which every non-empty subset has a least element — the property that makes induction work.

---

## Chapter 6. Infinity and the sizes of sets

### Counting by pairing

How do you know two finite sets have the same size, without counting? Pair them up. If every guest at a dinner has exactly one chair and every chair one guest, there are as many guests as chairs. A bijection *is* "same size".

Georg Cantor, in the 1870s and 1880s, took this definition seriously for *infinite* sets: two sets have the same **cardinality** if there is a bijection between them. The results were shocking.

### Countable sets

The natural numbers ℕ = {0, 1, 2, …} are the standard infinite set. A set is **countable** if it is in bijection with ℕ (or is finite).

- The even numbers are countable: *n* ↦ 2*n* is a bijection from ℕ. So there are "as many" even numbers as natural numbers, even though the evens are a proper part of ℕ. (For infinite sets, "a part can be as big as the whole".)
- The integers ℤ are countable: list them 0, 1, −1, 2, −2, 3, −3, ….
- The fractions ℚ are countable: arrange them in a grid (row *p*, column *q* holds *p*/*q*) and walk the grid diagonally.

### Cantor's diagonal argument

Is *every* infinite set countable? No. Cantor proved that the real numbers — or, more simply, the set of all infinite sequences of 0s and 1s — is **not** countable.

The proof: suppose you had a list *s*₀, *s*₁, *s*₂, … of all infinite 0/1 sequences. Build a new sequence *d* by flipping the diagonal: the *n*-th digit of *d* is the opposite of the *n*-th digit of *s*ₙ. Then *d* differs from *s*₀ in position 0, from *s*₁ in position 1, and so on — so *d* is not on the list. Contradiction: the list was not complete after all.

A general form: **Cantor's theorem**. For any set *A*, there is no surjection from *A* onto its power set 𝒫(*A*). Given any *f* : *A* → 𝒫(*A*), the set

  *D* = {*a* ∈ *A* | *a* ∉ *f*(*a*)}

is not *f*(*a*) for any *a*: if *D* = *f*(*a*), then *a* ∈ *D* exactly when *a* ∉ *D*. So there are always strictly more subsets than elements, and there is an unending hierarchy of infinities.

> **⭐ Key point.** The diagonal argument is one of the most important patterns in all of logic. It reappears as **Russell's paradox** (Chapter 7), **Gödel's incompleteness theorem** and **Turing's halting problem** (Chapter 32), and **Girard's paradox** in type theory (Chapter 21). The logician F. William Lawvere showed in 1969 that all of these are instances of a single theorem about self-reference. Seeing the same diagonal everywhere is one of the deep "relationships" in this subject.

Note also the logical form of the proof of Cantor's theorem: it assumes a surjection exists and derives a contradiction — so it proves a *negation* (¬∃ surjection). That is intuitionistically valid! Cantor's theorem holds in constructive mathematics and in type theory.

### The continuum hypothesis

Cantor asked: is there a size strictly between that of ℕ and that of the real numbers? He conjectured not (the **continuum hypothesis**, CH). The answer turned out to be the most dramatic result in set theory: Kurt Gödel (1938) showed CH cannot be *disproved* from the standard axioms, and Paul Cohen (1963) showed it cannot be *proved* either. CH is **independent** of ZFC. The axioms simply do not decide it.

> **🔗 Bridge.** Independence results show that "true" and "provable" come apart: the axioms we choose determine what we can prove, and some natural questions are left open. This idea, made precise by Gödel's incompleteness theorems (Chapter 32), is also why a theorem prover can only ever check proofs *relative to its axioms* — and why it matters which axioms a prover's kernel accepts (Chapter 24).

> **🧩 Running example.** Our theorem is *not* in any danger here: "every number is even or odd" is provable outright in very weak systems (a fragment of arithmetic with induction for simple formulas suffices). But consider "every even number greater than 2 is the sum of two primes" (Goldbach's conjecture). It is built from the same ingredients — evenness, ∀, ∃ — yet nobody knows whether it is provable. The step from our running example to Goldbach is a step from "decided by a short induction" to "open problem", and a reminder that what is provable depends on the axioms *and* on our ingenuity.

---

## Chapter 7. The foundational crisis

### Frege's dream

Around 1879–1903, Gottlob Frege set out to show that all of arithmetic could be derived from pure logic. His system included (in effect) unrestricted comprehension: any property defines a set. He invented the first fully formal logic — quantifiers and all — to do it. It was a monumental achievement.

### Russell's paradox

In 1902, as Frege's second volume was going to press, Bertrand Russell wrote to him. Consider the property "is a set that is not a member of itself". By unrestricted comprehension there is a set

  *R* = {*x* | *x* ∉ *x*}.

Is *R* ∈ *R*? If it is, then by the definition of *R* it is not. If it is not, then by the definition it is. Either way, contradiction. Frege's system was **inconsistent**: it could prove anything.

Compare with Cantor's theorem: *R* is exactly Cantor's diagonal set *D*, applied to the "set of all sets" with *f* the identity. The diagonal argument, which in Cantor's hands showed "there is no surjection", in an unrestricted system shows "there is no consistent theory".

> **⭐ Key point.** Russell's paradox is a *diagonal argument turned against the foundation itself*. The lesson is that you cannot have both (a) a collection of *all* collections and (b) the freedom to form any collection by any property. Every modern foundation is designed around this lesson. Set theory responds by **restricting comprehension** (Chapter 8). Type theory responds by **stratifying into types and universes** (Chapters 11 and 21).

### Two responses from Russell himself — and their descendants

Russell proposed a fix in 1908 and developed it with Alfred North Whitehead in *Principia Mathematica* (1910–1913): **the theory of types**. Every object has a *type* (level): individuals at level 0, sets of individuals at level 1, sets of those at level 2, and so on. A set may only contain things of the level below. Then "*x* ∈ *x*" is not false — it is *meaningless*, ungrammatical, because *x* cannot be at two levels at once. The paradox cannot even be stated.

> **🔗 Bridge.** This is the birth of **type theory**, and it was born as a *paradox-prevention device* in a foundation of mathematics — not, as people often assume, as a feature of programming languages. Programming languages adopted types decades later. The two uses — preventing paradoxes in logic and preventing crashes in programs — turn out to be the same use (Chapters 11 and 17).

> **🧩 Running example.** Russell's types would treat our sets carefully by level: numbers are individuals (level 0), *E* and *O* are sets of numbers (level 1), and {*E*, *O*} — the set of parity classes — is at level 2. Asking "is *E* ∈ *E*?" is not false but *ungrammatical*. Type theory keeps exactly this discipline: `Even 4` makes sense, `Even Even` is rejected by the type checker.

At almost the same moment, Ernst Zermelo (1908) proposed a different fix: keep a single universe of sets, but allow comprehension only *within an existing set*. This became **ZFC set theory**.

So in 1908 the two great foundations split:

```
                      Russell's paradox (1902)
                   ┌──────────┴──────────┐
   Zermelo (1908): restrict           Russell (1908): stratify
   which collections exist            what can be said about what
        │                                    │
      ZFC set theory                 Simple type theory (Church 1940)
   (mainstream mathematics)          → Martin-Löf type theory (1970s)
                                     → Calculus of Constructions (1980s)
                                     → Lean, Rocq, Agda
```

### Hilbert's programme

David Hilbert (1920s) proposed a way to put mathematics on unshakable ground: (1) formalize all of mathematics in a precise symbolic system; (2) prove, using only simple "finitary" reasoning that nobody could doubt, that the system is **consistent** (never proves a contradiction). He also hoped for (3) completeness (every statement decided) and (4) **decidability** — an algorithm that decides any mathematical statement (the *Entscheidungsproblem*).

### Brouwer and intuitionism

Meanwhile L. E. J. Brouwer (from 1907) attacked the whole style of reasoning that led to trouble. He argued that mathematics is a mental *construction*; a mathematical object exists only when we can construct it; a statement is true only when we have a proof. On this view, *P* ∨ ¬*P* is not automatically true: for an unsolved problem, we have neither a proof of *P* nor a proof of ¬*P*. Brouwer rejected the Law of Excluded Middle for infinite collections.

Hilbert famously replied that "taking the principle of excluded middle from the mathematician would be the same as … prohibiting the boxer the use of his fists." The resulting **Grundlagenstreit** (foundations dispute) was bitter. Mainstream mathematics sided with Hilbert and classical logic. But Brouwer's student Arend Heyting formalized intuitionistic logic (1930), and — half a century later — it turned out to be precisely the logic of *computation*.

> **🔗 Bridge.** Brouwer's philosophy sounded mystical in 1920 ("truth is mental construction"), but read "construction" as "**program**" and it becomes engineering: a proof of ∃*x*, *P*(*x*) is a program that outputs an *x*; a proof of *A* → *B* is a program converting proofs of *A* into proofs of *B*. Chapter 15 develops this (the BHK interpretation), and Chapter 17 shows it is exactly how type theory works.

> **🧩 Running example.** For Brouwer, "*n* is even or *n* is odd" is acceptable *because* we can always find out which: there is a procedure (halve and see what is left over). Contrast "the 10¹⁰⁰th digit of π is even or odd": classically true at once, but for Brouwer you are entitled to assert it only because a digit-computing procedure exists. Our theorem is the friendly case where the constructive and classical readings agree — and in Chapter 15 we will see that the *constructive* proof is strictly more informative.

### Gödel ends the dream (and starts a new one)

In 1931 Kurt Gödel proved his **incompleteness theorems**: any consistent formal system strong enough to do basic arithmetic (1) contains true statements it cannot prove, and (2) cannot prove its own consistency. In 1936 Alonzo Church and Alan Turing independently showed the Entscheidungsproblem is unsolvable: there is no algorithm deciding all mathematical statements.

Hilbert's programme in its original form was dead. But the tools built to kill it — precise definitions of formal system, proof, algorithm, and computable function — became the foundations of computer science, and the λ-calculus Church built for the job became the core of type theory.

> **⭐ Key point.** The negative results of the 1930s did *not* make formal proof useless. They showed that we cannot have an algorithm that *finds* every proof, nor a system that proves every truth. But checking a *given* proof is completely mechanical and easy. **That asymmetry — finding is hard, checking is easy — is exactly the niche theorem provers occupy.** Humans (and automation) search for proofs; a small trusted program checks them.

---

## Chapter 8. Axiomatic set theory: ZFC

### The idea

After Russell, set theory was rebuilt as an **axiomatic theory**: a list of axioms, written in first-order logic with a single non-logical symbol ∈, that say which sets exist. The standard system is **ZFC** — Zermelo–Fraenkel set theory with the axiom of Choice — finalized in the 1920s (Abraham Fraenkel and Thoralf Skolem added Replacement in 1922).

Crucially, ZFC is a theory *within* **classical first-order logic**. The logic is a separate, prior layer; the axioms sit on top.

### The axioms, one by one

1. **Extensionality.** Sets with the same elements are equal.
2. **Empty set.** There is a set with no elements, ∅.
3. **Pairing.** For any *a*, *b* there is a set {*a*, *b*}.
4. **Union.** For any set of sets, there is a set of all their elements (⋃).
5. **Power set.** For any set *A*, there is a set 𝒫(*A*) of all its subsets.
6. **Separation (restricted comprehension).** For any set *A* and property *P*, there is a set {*x* ∈ *A* | *P*(*x*)}. **This is the fix for Russell.** You may only carve a subset out of a set you already have; you can never form {*x* | *x* ∉ *x*} out of nothing.
7. **Replacement.** If *F* is a definable operation and *A* a set, then {*F*(*x*) | *x* ∈ *A*} is a set. (The image of a set is a set.)
8. **Infinity.** There is an infinite set — specifically, one containing ∅ and closed under *x* ↦ *x* ∪ {*x*}.
9. **Foundation (Regularity).** Every non-empty set has an element disjoint from it. Consequence: no set is a member of itself, and there are no infinite descending ∈-chains.
10. **Choice (AC).** Given any collection of non-empty sets, there is a function choosing one element from each.

Separation and Replacement are actually **axiom schemas**: infinitely many axioms, one for each formula *P* or *F*. This is because first-order logic cannot quantify over properties directly.

> **⭐ Key point.** Russell's paradox now becomes a *theorem*: **there is no set of all sets.** Proof: if *V* were the set of all sets, Separation would give {*x* ∈ *V* | *x* ∉ *x*}, which is Russell's *R*, contradiction. What was a disaster for Frege is a harmless fact for ZFC. Collections "too big to be sets" (like all sets, or all groups) are called **proper classes**, and ZFC can talk about them only indirectly.

### Building mathematics out of nothing

The astonishing fact about ZFC is that it starts from the empty set and nothing else. Every mathematical object is a set built from ∅.

**Natural numbers (von Neumann, 1923):**
- 0 := ∅
- 1 := {0} = {∅}
- 2 := {0, 1} = {∅, {∅}}
- *n* + 1 := *n* ∪ {*n*}

So each number is the set of all smaller numbers, and *m* < *n* is just *m* ∈ *n*. The Axiom of Infinity guarantees a set containing all of these; the smallest such set is ℕ (called ω).

**Pairs:** Kuratowski's {{*a*}, {*a*, *b*}}.
**Integers:** pairs of naturals modulo (*a*, *b*) ∼ (*c*, *d*) iff *a* + *d* = *b* + *c* (the pair (*a*, *b*) "means" *a* − *b*).
**Rationals:** pairs of integers modulo cross-multiplication.
**Reals:** Dedekind cuts (sets of rationals) or Cauchy sequences modulo "getting arbitrarily close".
**Functions:** sets of pairs.

Everything is a set. Everything is made of ∅ and braces.

### Junk theorems

Because everything is a set, ZFC can ask questions that make no mathematical sense, and they have answers:

- Is 1 ∈ 2? *Yes* (since 2 = {0, 1}).
- Is 0 ∈ (3, 5)? Depends on how the pair was encoded.
- What is the intersection of the number π and the function sin? Some definite set, depending on encodings.

These "junk theorems" are harmless — mathematicians never ask such questions — but they show that set-theoretic encodings carry **accidental structure** that the mathematical idea did not have. ZFC cannot by itself tell the difference between a property of "the number 2" and a property of "this particular encoding of 2".

> **⚖️ Why this choice?** ZFC accepts junk theorems as the price of extreme simplicity: one kind of object (sets), one relation (∈), one logic (classical first-order). For the mathematical community of the twentieth century — which needed a *common, minimal reference point* to settle foundational worries, but did most actual work informally — this was an excellent trade. Type theory makes the opposite trade: more primitive notions, but "Is 1 ∈ 2?" becomes a *type error*, a question you cannot even ask (Chapter 25).

### The Axiom of Choice

AC says: given any family of non-empty sets, you can pick one element from each, even infinitely many, even with no rule for choosing. It sounds obvious, yet it has startling consequences:

- Every set can be well-ordered (even the real numbers).
- Every vector space has a basis.
- The **Banach–Tarski paradox**: a solid ball can be cut into finitely many pieces and reassembled into two balls the same size as the original. (The pieces are not measurable; they cannot be physically realised.)

Gödel (1938) and Cohen (1963) showed AC is independent of ZF: neither provable nor refutable. Most mathematicians accept it.

> **🔗 Bridge.** AC is the archetype of a **non-constructive** principle: it asserts that a choice function *exists* without giving one. In type theory, a weak form of choice is actually *provable* — if you have a proof of "∀*x*, ∃*y*, *R*(*x*, *y*)" in the constructive sense, that proof *contains* the function picking *y* from *x* (Chapter 20). The strong, set-theoretic AC is different, and in Lean it is added as an *axiom*, `Classical.choice`. A remarkable theorem (Diaconescu, 1975) shows that this axiom, together with extensionality principles, *implies the Law of Excluded Middle*. So in Lean, choice is what makes the logic classical (Chapter 24).

> **🧩 Running example.** Our theorem needs no choice at all: for each *n*, the induction proof *builds* the half *m*. So the "choice function" *n* ↦ (a half of *n*, and whether there is a remainder) is not chosen by an axiom; it is *computed by the proof*. That is exactly the type-theoretic choice theorem of Chapter 20, applied to our example: from "∀*n*, ∃*m*, *n* = *m* + *m* ∨ *n* = *m* + *m* + 1" read constructively, you get the function `half` for free.

### What ZFC gives us — and what it does not

ZFC gives a single, agreed-upon standard in which essentially all of mainstream mathematics can be formalized *in principle*. But "in principle" hides a lot: nobody writes ZFC proofs. A fully formal ZFC proof that 1 + 1 = 2 would be enormous, because every concept must be unfolded into sets and ∈. ZFC is a *foundation*, not a *working language*.

> **🔗 Bridge.** When people first built computer proof checkers, they discovered that a foundation also needs to be a *working language*: concise, structured, checkable, and computable. ZFC was not designed for this. Type theory — where definitions carry their types, functions compute, and logic is built in — turned out to suit machines much better (Chapter 26). But ZFC remains the yardstick: when we ask "how strong is Lean's logic?", we compare it to ZFC (it is a bit stronger; Chapter 25).

> **🧩 Running example.** In ZFC, our *E* is {*n* ∈ ω | ∃*m* ∈ ω, *n* = *m* + *m*}, obtained by Separation from ω, where every number is a von Neumann set and + is a set-theoretic function defined by recursion on ω. A fully formal ZFC proof that *E* ∪ *O* = ω unfolds all of this into ∈ and logic — long and opaque. In Lean (Appendix A) the same theorem is about ten lines, and the definition of `Even` sits directly on top of the inductive type `Nat`. That difference in effort is a large part of why machines prefer type theory.

---

# Part III — Computation and Types

Part II followed the *mathematical* stream: what are objects, what exists, what is true. Part III follows the *computational* stream: what can be computed, and how do we make computation reliable. The two streams will merge in Part V.

## Chapter 9. Functional programming: computing with functions

### Two styles of programming

Most popular programming languages are **imperative**: a program is a sequence of commands that change the machine's memory ("set *x* to 5; add 1 to *x*; print *x*"). **Functional** programming takes a different view: a program is an **expression** that is *evaluated* to a value, the way 3 × (4 + 1) is evaluated to 15. Variables never change once given a value; there is no "set *x* to …". Functions are values like any other.

Why does this matter for us? Because a functional program looks exactly like a mathematical definition. Compare:

```lean
def double (n : Nat) : Nat := 2 * n
```

with the mathematician's "let double(*n*) = 2*n*". Since evaluation is just substitution and simplification, reasoning about a functional program is ordinary algebra: double(3) = 2 × 3 = 6. This is the first reason theorem provers are built on functional languages: **the program and the mathematics are the same text.**

### Types

Every expression has a **type**, describing what kind of value it is:

```lean
-- syntax: `#check e` prints the type of e (shown here in the comments).
#check 3          -- 3 : Nat
-- syntax: text in double quotes is a String.
#check "hello"    -- "hello" : String
#check double     -- double : Nat → Nat
-- syntax: `(a, b)` is a pair; its type `A × B` (× is typed \times) is a product type.
#check (3, "a")   -- (3, "a") : Nat × String
```

A **type checker** examines the program *before running it* and rejects nonsense like `double "hello"` — doubling a string. This catches whole classes of errors without ever running the code.

> **⭐ Key point.** A type is a *guarantee* known in advance. "*f* : Nat → Nat" guarantees that whenever you give *f* a natural number, you get back a natural number. Types are lightweight *specifications*, and type checking is lightweight *verification*. Dependent types (Part VI) make types expressive enough that the specification can be *any mathematical statement* — and then type checking becomes full theorem checking.

### Defining your own types: inductive types

Functional languages let you define new types by listing the ways to build their values. The natural numbers in Lean are defined like this:

```lean
-- syntax: `inductive T where` declares a brand-new type T. Each following line,
--   starting with `|`, is a constructor: one way to build an element of T.
inductive Nat where
  -- syntax: `| name : T` is a constructor that needs no inputs.
  | zero : Nat            -- zero is a natural number
  -- syntax: `| name (n : Nat) : T` is a constructor that takes an input n.
  | succ (n : Nat) : Nat  -- if n is a natural number, so is succ n
```

That's it. The number 3 is `succ (succ (succ zero))`. The two lines are called **constructors**. Lists, trees, booleans, and even logical connectives (!) are defined the same way:

```lean
inductive Bool where
  | false : Bool
  | true : Bool

-- syntax: `(α : Type)` makes List take a *type* as a parameter, so `List Nat` and
--   `List String` are different types. α is typed \a; Type is "the type of types".
inductive List (α : Type) where
  | nil : List α                      -- the empty list
  | cons (head : α) (tail : List α) : List α
```

### Pattern matching and recursion

To define a function on an inductive type, you say what to do for each constructor. This is **pattern matching**:

```lean
-- syntax: a definition can skip `:=` and instead list cases, each starting with `|`.
--   This is pattern matching: Lean picks the first line whose pattern fits the inputs.
def add : Nat → Nat → Nat
  -- syntax: patterns for several inputs are separated by commas.
  -- syntax: `.zero` is short for `Nat.zero`; Lean fills in `Nat` from the expected type.
  | m, .zero   => m
  | m, .succ n => .succ (add m n)

-- syntax: curly braces `{α : Type}` mark an *implicit* input: you never pass it,
--   Lean works it out from the list you give.
def length {α : Type} : List α → Nat
  | .nil       => 0
  -- syntax: `_` is a pattern that matches anything and ignores it.
  | .cons _ t  => length t + 1
```

These are exactly the recursive definitions of Chapter 2, now executable. Notice that `add` takes its arguments one at a time — its type is `Nat → Nat → Nat`, meaning `Nat → (Nat → Nat)`: give it *m*, and you get back a function waiting for *n*. That is **currying**, which we will meet again as a logical equivalence and as a type isomorphism.

### Termination

There is a catch. A program that calls itself might never stop:

```lean
def loop (n : Nat) : Nat := loop n   -- Lean rejects this
```

General-purpose languages allow such programs. A theorem prover **cannot**, and the reason is important enough to state carefully: in Part V we will see that a program of type *T* counts as a *proof* of the statement *T*. A program that never finishes could be given *any* type — `loop : Nat → False` would type-check if we allowed it — and would therefore "prove" anything. So theorem provers require that every function **terminates**, usually by checking that recursive calls are made on structurally smaller arguments (as in `add` and `length` above).

> **⭐ Key point.** *Non-termination is logical inconsistency.* An infinite loop is a fake proof. This is why proof assistants insist that all functions terminate, and why the languages inside them are deliberately *not* Turing-complete in their logical core.

> **🔗 Bridge.** The question "which programs terminate?" is undecidable in general (Turing's halting problem, Chapter 32). So provers cannot accept exactly the terminating programs; they accept a safe, checkable *subset* (structural recursion, or recursion with an explicit proof that something decreases). This is a concrete case of the "checking is easy, deciding is impossible" theme from Chapter 7.

> **🧩 Running example.** `isEven` terminates because each recursive call is on *n* from *n* + 1 — a structurally smaller argument — and Lean checks this automatically. A tempting but broken variant, `isEven n := !isEven (n + 1)`, calls itself on a *bigger* argument and never stops; Lean rejects it. And a function claiming the type `(n : Nat) → Even n ∨ Odd n` that looped forever would be a fake proof of our theorem, which is precisely why termination is mandatory.

---

## Chapter 10. The lambda calculus

### Church's tiny language

In the early 1930s Alonzo Church designed a minimal formal system of functions, the **λ-calculus** (lambda calculus). It was meant as part of a foundation for logic, and it is small enough to describe completely in a few lines. There are only three kinds of expression (called **terms**):

1. **Variables:** *x*, *y*, *z*, …
2. **Abstraction:** λ*x*. *t* — "the function that takes *x* and returns *t*". (In Lean: `fun x => t`.)
3. **Application:** *t* *u* — "apply the function *t* to the argument *u*".

There is only one computation rule, **β-reduction**:

  (λ*x*. *t*) *u* ⟶ *t*[*x* := *u*]

"Applying a function to an argument means substituting the argument for the parameter in the body." Example: (λ*x*. *x* + 1) 4 ⟶ 4 + 1. (Strictly, the pure λ-calculus has no + or numbers; we will see how to build them.)

That is the entire language. No numbers, no booleans, no loops, no data structures — and yet it can express *every computable function*.

### Bound variables and α-equivalence

In λ*x*. *x* + *y*, the variable *x* is **bound** (it is the parameter) and *y* is **free** (it refers to something outside). The name of a bound variable does not matter: λ*x*. *x* and λ*z*. *z* are the same function (the identity). This is **α-equivalence**.

Substitution must avoid **variable capture**. Substituting *x* for *y* in λ*x*. *y* must *not* give λ*x*. *x* (that changes the meaning from "constant function returning *y*" to "identity"); we must first rename the bound variable: λ*z*. *x*. Getting this right is notoriously fiddly, and proof assistants use techniques like **de Bruijn indices** (replacing names by numbers counting binders) to avoid the problem entirely.

### Encoding data as functions: Church numerals

How do you get numbers out of pure functions? Church's idea: the number *n* is "the act of doing something *n* times".

- 0 := λ*f*. λ*x*. *x* (apply *f* zero times)
- 1 := λ*f*. λ*x*. *f* *x*
- 2 := λ*f*. λ*x*. *f* (*f* *x*)
- 3 := λ*f*. λ*x*. *f* (*f* (*f* *x*))

Successor, addition, and multiplication are then small λ-terms. Booleans are encoded too: true := λ*a*. λ*b*. *a* (pick the first), false := λ*a*. λ*b*. *b* (pick the second), and "if *c* then *a* else *b*" is just *c* *a* *b*.

> **⭐ Key point.** In the λ-calculus, *data is behaviour*. A number is what it does (iterate); a boolean is what it does (choose). This idea — defining things by how they can be *used* — resurfaces in type theory as **elimination rules** (Chapter 21) and in category theory as **universal properties** (Chapter 30).

### Non-termination and the Y combinator

Consider Ω := (λ*x*. *x* *x*) (λ*x*. *x* *x*). One β-step gives… Ω again. It reduces forever. The untyped λ-calculus permits self-application *x* *x*, and self-application permits infinite loops.

Worse (or better, for programmers): the term

  Y := λ*f*. (λ*x*. *f* (*x* *x*)) (λ*x*. *f* (*x* *x*))

satisfies Y *g* = *g* (Y *g*) for every *g*. It is a **fixed-point combinator**, and it lets you write any recursive function — including ones that never stop.

Now look closely at *x* *x*: a thing applied to itself. Compare Russell's *x* ∈ *x* and Cantor's "*a* ∉ *f*(*a*)". The Y combinator is the **diagonal argument** again, this time as a program. Church's original system, which tried to use the λ-calculus as a *logic*, was shown inconsistent by Kleene and Rosser (1935) for essentially this reason — and Curry's paradox gives a short version: using Y, one can build a term that "proves" any proposition.

> **🔗 Bridge.** The untyped λ-calculus is a perfect *programming* language (it is Turing-complete, equivalent to Turing machines — the **Church–Turing thesis**) but a disastrous *logic*: self-application lets you prove anything. Exactly as in set theory, the cure is to forbid unrestricted self-reference. And the cure Church chose (1940) was Russell's: **types**.

> **🧩 Running example.** With Church numerals, parity is beautifully short: **isEven := λ*n*. *n* not true** — "apply `not` to `true`, *n* times". So isEven 3 = not (not (not true)) = false. This is the recursive definition from Chapter 2 with the recursion done *by the number itself*. Typed, this term is fine; it is self-application like *x x* that types will forbid, not iteration like this.

### Confluence

One more property: the **Church–Rosser theorem** (1936) says that if a term can be reduced in two different ways, the results can always be brought back together by further reduction. So a term has at most one final, fully reduced form (its **normal form**), no matter what order you compute in. This guarantees that "the value of an expression" is well defined — a property every proof assistant relies on when it checks whether two expressions are equal by computing them.

---

## Chapter 11. Simple types

### Adding types to the λ-calculus

The **simply typed λ-calculus** (STLC), introduced by Church in 1940, assigns a type to every term. Types are built from some **base types** (say *o*, or Nat, Bool) using the arrow:

  types *A*, *B* ::= base types | *A* → *B*

A **typing judgment** has the form

  Γ ⊢ *t* : *A*

read "in context Γ, the term *t* has type *A*". The **context** Γ is a list of assumptions about the types of free variables, like *x* : Nat, *f* : Nat → Bool.

### The typing rules

There are just three rules, one for each kind of term. They are written as fractions: if the things above the line hold, the thing below holds.

**Variable:**

```
   (x : A) is in Γ
  ─────────────────
     Γ ⊢ x : A
```

**Abstraction (introducing a function):**

```
      Γ, x : A ⊢ t : B
  ───────────────────────
   Γ ⊢ (λx. t) : A → B
```

"If, assuming *x* has type *A*, the body *t* has type *B*, then the function λ*x*. *t* has type *A* → *B*."

**Application (using a function):**

```
   Γ ⊢ f : A → B     Γ ⊢ a : A
  ──────────────────────────────
           Γ ⊢ f a : B
```

"If *f* takes *A*s to *B*s and *a* is an *A*, then *f* *a* is a *B*."

Now look at the term *x* *x*. For it to type-check, *x* would need type *A* → *B* (to be a function) and also type *A* (to be its argument). So *A* = *A* → *B*, which is impossible for finite types. **Self-application is untypable.** Ω and Y have no type. The diagonal is blocked.

### Strong normalization

The payoff: in the STLC, **every well-typed term terminates**. No matter how you reduce, you always reach a normal form in finitely many steps. This is the **strong normalization** theorem (W. W. Tait, 1967, gave the classic proof method).

The price: the STLC is not Turing-complete. You cannot write every program. That is the deal — and for a *logic*, it is exactly the right deal.

> **⭐ Key point.** Types trade expressiveness for guarantees. Untyped λ-calculus: every computable function, but programs may loop and the "logic" is inconsistent. Simply typed λ-calculus: every program terminates, the logic is consistent, but some programs can't be written. Proof assistants live on the "guarantees" side of this trade and then work hard to win back expressiveness (with inductive types, dependent types, and universes).

### Look at the typing rules again

Erase the terms from the rules and keep only the types:

```
   A, ⊢ B             A → B     A
  ────────           ──────────────
   A → B                   B
```

The left rule says: "if, assuming *A*, you can derive *B*, then you can conclude *A* → *B*". That is the rule for proving an implication (direct proof, Chapter 4). The right rule says: "from *A* → *B* and *A*, conclude *B*". That is **modus ponens**, the oldest rule of logic.

The typing rules of the simply typed λ-calculus *are* the rules of logic for implication.

> **🔗 Bridge.** This observation — made by Haskell Curry in the 1930s for combinators and by William Howard in 1969 for natural deduction — is the **Curry–Howard correspondence**, and it is the hinge on which this entire document turns. Before we can state it fully, we need to make logic itself into a formal system with rules like these. That is Part IV. Then Part V shows that the rules for logic and the rules for types are the same rules.

> **🧩 Running example.** In the STLC, `isEven : Nat → Bool` (given Nat and Bool as base types). Its type is a guarantee: a number in, a boolean out, and evaluation always terminates. But the type says nothing about *which* boolean — `fun _ => true` has the same type. Simple types cannot express "returns true exactly on even numbers". Making the *type* carry that specification needs types that mention values, i.e. dependent types (Chapter 20). Simple types give us the logic of →; we still need ∀ and ∃ to state our theorem.

### The connection back to Russell

Russell's types (1908) stratified *sets* to block *x* ∈ *x*. Church's types (1940) stratified *functions* to block *x* *x*. Both are the same move: give every object a level so that self-reference becomes ungrammatical. Church's *Simple Theory of Types* was in fact intended as a foundation of mathematics — a cleaned-up version of *Principia* — and it lives on today as **higher-order logic (HOL)**, the foundation of the Isabelle/HOL and HOL4 proof assistants.

> **⚖️ Why this choice?** Why did type theory win in computer proof assistants when set theory won among mathematicians? Part of the answer is already visible: type theory comes *with* a notion of computation (β-reduction) and a built-in check for meaningfulness (type checking). A computer proof checker needs both. Set theory has neither built in. Chapter 26 develops this in detail.

---

# Part IV — Logic as a Formal System

## Chapter 12. Syntax, semantics, soundness, completeness

### Two sides of a logic

Every formal logic has two sides, and confusing them is the most common beginner's mistake.

- **Syntax** is about symbols and rules: which strings of symbols are formulas, and which formulas can be *derived* by applying the inference rules. Syntax knows nothing about meaning; it is a game played with marks on paper. We write Γ ⊢ *P*: "*P* is **derivable** (provable) from assumptions Γ."
- **Semantics** is about meaning: what a formula *says* about some structure, and whether it is *true* there. We write Γ ⊨ *P*: "*P* is **true** in every situation where all of Γ are true" (*P* is a **valid consequence** of Γ).

The symbol ⊢ ("turnstile") is about proof; ⊨ ("double turnstile") is about truth.

### Soundness and completeness

The two sides are connected by two theorems that every good logic should have:

- **Soundness:** if Γ ⊢ *P* then Γ ⊨ *P*. *Everything provable is true.* The rules never lead you astray.
- **Completeness:** if Γ ⊨ *P* then Γ ⊢ *P*. *Everything true is provable.* The rules are strong enough.

For classical propositional logic, the semantics is truth tables, and both theorems hold. For classical first-order logic (with ∀ and ∃), Gödel proved completeness in his 1929 thesis — not to be confused with his *incompleteness* theorems of 1931!

> **⭐ Key point.** *Completeness* (1929) and *incompleteness* (1931) are about different things. Completeness: first-order **logic** proves everything that is true in **all** models of your axioms. Incompleteness: any consistent **theory** strong enough for arithmetic has statements that are true in the **intended** model (the real natural numbers) but are not provable — because they are false in some *other*, unintended model. Both are true at once.

### Object language and metalanguage

When we study a logic mathematically, there are two levels: the **object language** (the formal logic being studied, with its symbols ∧, →, ⊢) and the **metalanguage** (the language we use to talk *about* it — ordinary mathematics, in English). Soundness is a theorem *about* the object language, proved *in* the metalanguage.

> **🔗 Bridge.** In a theorem prover, this two-level structure becomes concrete and useful. Lean's type theory is an object language, and you can define *another* logic inside Lean and prove its soundness *in Lean* — Lean acting as the metalanguage. This repository does exactly this kind of thing for hardware model-checking algorithms. A great deal of modern verified software is "a formal system, formalized inside a formal system".

> **🧩 Running example.** Syntax: the formula ∀*n*, (∃*m*, *n* = *m* + *m*) ∨ (∃*m*, *n* = *m* + *m* + 1) is a string of symbols. Semantics: in the standard model ℕ it is **true** (⊨). Proof: it is **derivable** from the axioms of arithmetic with induction (⊢). Soundness says the derivation guarantees truth in *every* model of those axioms, including strange non-standard ones — and indeed, in every model of Peano arithmetic, every element (even a non-standard "infinite" one) is even or odd.

---

## Chapter 13. Natural deduction and the sequent calculus

### Gentzen's insight

Early formal logics (Frege's, Hilbert's) had many axioms and only one or two rules (like modus ponens). Proofs in these "Hilbert systems" are short to define but horrible to write: proving *P* → *P* takes five steps of unnatural axiom-juggling.

In 1934–35 Gerhard Gentzen designed **natural deduction**, a system meant to mirror how mathematicians actually reason: by making temporary assumptions, and by having, for each connective, rules to *introduce* it (prove it) and rules to *eliminate* it (use it).

### The rules of natural deduction

Each rule shows premises above a line and the conclusion below. Brackets [*P*] mark a temporary assumption that is **discharged** (no longer needed) by the rule.

**Conjunction (∧)**

```
   P    Q             P ∧ Q          P ∧ Q
  ────────  ∧I       ───────  ∧E₁   ───────  ∧E₂
   P ∧ Q                P              Q
```

To prove "*P* and *Q*", prove each. To use "*P* and *Q*", take either part.

**Implication (→)**

```
   [P]
    ⋮
    Q                 P → Q     P
  ─────── →I        ──────────────  →E
   P → Q                  Q
```

To prove *P* → *Q*, assume *P* and derive *Q* (then discharge the assumption). To use *P* → *Q*, supply *P* (modus ponens).

**Disjunction (∨)**

```
     P              Q                       [P]   [Q]
  ─────── ∨I₁    ─────── ∨I₂      P ∨ Q     ⋮     ⋮
   P ∨ Q          P ∨ Q                     R     R
                                  ───────────────────── ∨E
                                            R
```

To prove "*P* or *Q*", prove one of them (and you must say which!). To use "*P* or *Q*", show your goal *R* follows in either case — proof by cases.

**Falsity (⊥)**

```
    ⊥
  ─────  ⊥E   (ex falso quodlibet: "from falsehood, anything")
    P
```

There is no introduction rule for ⊥ — you cannot prove falsity from nothing. Negation is defined as ¬*P* := *P* → ⊥.

**Universal (∀)**

```
     P(x)    (x arbitrary)          ∀x, P(x)
  ──────────────────── ∀I          ────────── ∀E
       ∀x, P(x)                       P(t)
```

**Existential (∃)**

```
                                              [P(x)]
      P(t)                    ∃x, P(x)          ⋮
  ──────────── ∃I                               R
   ∃x, P(x)                ────────────────────────── ∃E   (x not free in R)
                                       R
```

To prove "there exists", give a witness *t*. To use "there exists", reason about an unnamed *x* that has the property.

### The rule that makes logic classical

The rules above define **intuitionistic** logic (more precisely, intuitionistic natural deduction NJ). To get **classical** logic (NK), Gentzen added *one* more rule. Any of the following equivalent choices works:

- **Excluded middle:** *P* ∨ ¬*P* may be asserted at any time.
- **Double negation elimination:** from ¬¬*P*, conclude *P*.
- **Reductio ad absurdum:** if assuming ¬*P* leads to ⊥, conclude *P*.

> **⭐ Key point.** Classical logic = intuitionistic logic + one extra principle. Everything intuitionistic is classically valid, but not vice versa. So intuitionistic logic is not a "different" logic so much as a **more careful** one: it simply refuses one principle, and in exchange every proof carries more information.

### Harmony: why introduction and elimination fit

Look at each connective: the elimination rule extracts *exactly* what the introduction rule put in. If you introduce *P* ∧ *Q* from proofs of *P* and *Q*, and then immediately eliminate to get *P*, you have made a pointless detour — you already had the proof of *P*. Gentzen and later Dag Prawitz (1965) showed that every proof can be simplified by removing such detours, yielding a **normal proof** that never introduces something only to immediately eliminate it.

This **normalization** of proofs has a striking consequence: a normal proof of ⊥ from no assumptions would have to end with an introduction rule for ⊥, and there is none. So **normalization implies consistency**.

> **🔗 Bridge.** "Removing a detour" in a proof — introduce then immediately eliminate — is going to turn out to be *exactly* β-reduction in the λ-calculus: build a function (λ, the →I rule) and immediately apply it (the →E rule) ⟶ substitute. **Proof normalization is program evaluation.** And "normalization implies consistency" is the logical twin of "strong normalization of typed λ-calculus" (Chapter 11). Chapter 17 makes this precise.

> **🧩 Running example.** A natural-deduction proof that 4 is even or odd needs no induction: show 4 = 2 + 2 (so ∃*m*, 4 = *m* + *m* by ∃I with witness 2), then apply ∨I₁. Now take the general induction proof and *instantiate* it at *n* = 4. That creates detours (a general ∀-proof immediately used at 4). Normalizing the proof removes them — and what remains is exactly "∨I₁ applied to ∃I with witness 2". **Normalizing the general proof at 4 computes the answer: left case, half = 2.**

### The sequent calculus

Gentzen also introduced the **sequent calculus**, where the basic objects are **sequents** Γ ⊢ Δ: "if all of Γ hold, then at least one of Δ holds." Instead of introduction and elimination rules, each connective has *left* rules (how to use it as an assumption) and *right* rules (how to prove it as a conclusion).

His central result, the **Hauptsatz** or **cut-elimination theorem**, says the "cut" rule (using a lemma) can always be eliminated. A cut-free proof only contains subformulas of what it proves — the **subformula property** — which makes proof search systematic and is the basis of many automated provers.

A pretty fact: in the sequent calculus, the difference between classical and intuitionistic logic is purely *structural*. Classical logic allows many formulas on the right of ⊢; intuitionistic logic allows at most one. One conclusion at a time = one construction at a time.

> **🔗 Bridge.** When you write a proof with **tactics** in Lean, you are working in something very close to a sequent calculus: the "goal view" shows hypotheses above a turnstile `⊢` and one goal below it, and each tactic applies a left or right rule. `intro` is a right rule for →; `cases h` is a left rule for ∨ or ∧. Lean's goal display literally prints `⊢`.

> **🧩 Running example.** In the inductive step of our theorem, Lean shows the sequent:
>
> ```
> k : Nat
> ih : Even k ∨ Odd k
> ⊢ Even (k + 1) ∨ Odd (k + 1)
> ```
>
> `cases ih` is the left rule for ∨ (two new sequents, one with `Even k`, one with `Odd k`); `right` / `left` are the right rules for ∨; `exact ⟨m, _⟩` is the right rule for ∃.

---

## Chapter 14. Classical logic

### The bivalent picture

Classical logic rests on **bivalence**: every proposition is either true or false, determinately, whether or not we know which. Its natural semantics is truth tables, and more generally **Boolean algebras**: structures with ∧, ∨, ¬, ⊤, ⊥ satisfying the familiar laws plus *P* ∨ ¬*P* = ⊤. The power set of any set, under ∪, ∩, and complement, is a Boolean algebra.

### Characteristic principles

All of the following are classically valid but not intuitionistically provable (and they are all equivalent to each other over intuitionistic logic, in the sense that adding any one gives the rest):

- **Excluded middle:** *P* ∨ ¬*P*.
- **Double negation elimination:** ¬¬*P* → *P*.
- **Peirce's law:** ((*P* → *Q*) → *P*) → *P*. (Notice: it uses only →, no negation at all!)
- **Classical contrapositive:** (¬*Q* → ¬*P*) → (*P* → *Q*).
- **Material implication:** (*P* → *Q*) → (¬*P* ∨ *Q*).

And for quantifiers: ¬∀*x*, *P*(*x*) → ∃*x*, ¬*P*(*x*).

### Non-constructive existence: a famous example

**Claim.** There exist irrational numbers *a* and *b* such that *a*ᵇ is rational.

**Proof.** Consider √2^√2. By excluded middle, it is either rational or irrational.
- If rational, take *a* = *b* = √2. Done.
- If irrational, take *a* = √2^√2 and *b* = √2. Then *a*ᵇ = √2^(√2 · √2) = √2² = 2, rational. Done.

This is a perfectly valid classical proof. But read it again: *it doesn't tell you which pair works!* It proves that one of two candidates succeeds without identifying it. (In fact √2^√2 is irrational, by the Gelfond–Schneider theorem of 1934 — but that is a separate, much harder result.)

> **⭐ Key point.** Classical logic allows proofs of existence that give no witness, and proofs of "*A* or *B*" that don't say which. This is extremely convenient — and it is exactly the information a *computer* would need to extract an answer from a proof.

### Why mathematicians love classical logic

- It matches the intuition that mathematical facts are definite, independent of our knowledge.
- Proofs are often shorter: proof by contradiction, case splits on undecided questions, and non-constructive existence are powerful tools.
- Most of twentieth-century mathematics was written classically; rewriting it constructively ranges from easy to impossible (some classical theorems are *false* in some constructive settings).

> **🔗 Bridge.** Lean's Mathlib is thoroughly classical — it uses excluded middle and choice freely — even though Lean's *core* logic is intuitionistic. This is a deliberate engineering decision: intuitionistic core (so programs compute and the kernel stays simple) plus classical axioms (so mathematicians can work as they always have). Chapter 24 explains how these coexist.

> **🧩 Running example.** A *classical* "proof" of even-or-odd might go: "by excluded middle, *n* is even or not; if not even, then … it must be odd." The final step still needs an argument (that "not even" implies odd), so classical logic buys little here, and it **loses** something: a proof via excluded middle no longer tells a computer *which* case holds. Our inductive proof uses no excluded middle and, as Chapter 17 shows, doubles as a parity-and-halving algorithm.

---

## Chapter 15. Intuitionistic logic

### The BHK interpretation

Instead of asking "when is *P* true?", intuitionistic logic asks "**what counts as a proof of *P*?**". The answer, called the **Brouwer–Heyting–Kolmogorov (BHK) interpretation**, defines proofs connective by connective:

| Proposition | A proof of it is… |
|---|---|
| *P* ∧ *Q* | a pair: a proof of *P* together with a proof of *Q* |
| *P* ∨ *Q* | a proof of *P* or a proof of *Q*, **together with a tag saying which** |
| *P* → *Q* | a **method** (function) turning any proof of *P* into a proof of *Q* |
| ⊥ | there is no proof of ⊥ |
| ¬*P* (= *P* → ⊥) | a method turning any proof of *P* into a proof of ⊥ — i.e. showing *P* is refutable |
| ∀*x* ∈ *A*, *P*(*x*) | a method that, given any *a* ∈ *A*, produces a proof of *P*(*a*) |
| ∃*x* ∈ *A*, *P*(*x*) | a pair: a **specific** *a* ∈ *A* (the witness) and a proof of *P*(*a*) |

Read the table as a specification of data. A proof of a conjunction is a pair. A proof of a disjunction is a tagged choice. A proof of an implication is a function. A proof of an existential is a witness plus evidence.

> **⭐ Key point.** **This table is the Curry–Howard correspondence in embryo.** Replace "proof of *P*" with "program of type *P*", "pair" with "pair type", "method" with "function", "tag saying which" with "sum type" — and you have type theory. Chapter 17 does exactly that.

### Why excluded middle fails under BHK

A proof of *P* ∨ ¬*P* must be *either* a proof of *P* *or* a refutation of *P*, with a tag. For *P* = "the Goldbach conjecture" (an unsolved problem), we have neither. So we cannot assert *P* ∨ ¬*P* for this *P*. A general proof of "∀*P*, *P* ∨ ¬*P*" would be a *universal procedure deciding every proposition* — and the 1930s showed no such procedure exists. Intuitionistic logic does not say *P* ∨ ¬*P* is false; it says we are not entitled to assert it without a decision.

However, intuitionistic logic does prove **¬¬(*P* ∨ ¬*P*)**: "it is absurd to deny excluded middle". Here is the proof as a program, in Lean:

```lean
-- syntax: `Prop` is the type of propositions. ¬ is typed \not and ∨ is typed \or.
theorem not_not_em (P : Prop) : ¬¬(P ∨ ¬P) :=
  -- syntax: `fun h : T => …` is an unnamed function whose input h has type T.
  fun h : ¬(P ∨ ¬P) =>               -- assume excluded middle is refuted
    -- syntax: `Or.inl` / `Or.inr` build a proof of an "or" from its left / right side.
    h (Or.inr (fun p : P =>          -- then ¬P holds, because…
      h (Or.inl p)))                 -- …any proof of P would give P ∨ ¬P, refuting h
```

So excluded middle cannot be refuted; it just cannot be proved in general.

### What is lost and what is kept

**Kept** (intuitionistically valid):
- *P* → ¬¬*P*
- ¬¬¬*P* → ¬*P* (triple negation collapses to single)
- (*P* → *Q*) → (¬*Q* → ¬*P*)
- ¬(*P* ∨ *Q*) ↔ (¬*P* ∧ ¬*Q*)
- ¬∃*x*, *P*(*x*) ↔ ∀*x*, ¬*P*(*x*)
- (∃*x*, ¬*P*(*x*)) → ¬∀*x*, *P*(*x*)

**Lost** (not provable in general):
- *P* ∨ ¬*P*, ¬¬*P* → *P*, Peirce's law
- ¬(*P* ∧ *Q*) → (¬*P* ∨ ¬*Q*)
- ¬∀*x*, *P*(*x*) → ∃*x*, ¬*P*(*x*)

### Two special properties

Intuitionistic logic has properties classical logic lacks:

- **Disjunction property:** if ⊢ *P* ∨ *Q* (with no assumptions), then ⊢ *P* or ⊢ *Q*.
- **Existence property:** if ⊢ ∃*x*, *P*(*x*), then ⊢ *P*(*t*) for some specific term *t*.

These are precisely the "the proof contains the answer" properties. They are what makes **program extraction** possible: from a constructive proof that "for every input there exists a valid output", you can mechanically extract a program computing that output.

### Semantics I: Heyting algebras

Intuitionistic logic's algebraic models are **Heyting algebras**: like Boolean algebras, but without the requirement *P* ∨ ¬*P* = ⊤. The canonical example is the collection of **open sets** of a space, such as open intervals on the real line:

- ∧ is intersection, ∨ is union,
- ¬*U* is the *interior of the complement* — the largest open set disjoint from *U*.

Take *U* = (0, ∞), the positive reals. Its complement is (−∞, 0], whose interior is (−∞, 0). So *U* ∨ ¬*U* = (−∞, 0) ∪ (0, ∞) — everything *except the point 0*. Not the whole line! Excluded middle fails, because there is a "boundary" point that is neither definitely in *U* nor definitely out. And ¬¬*U* = interior of complement of (−∞, 0) = (0, ∞) = *U* here; but for *U* = (0,1) ∪ (1,2), ¬¬*U* = (0, 2) ≠ *U*, so double negation elimination fails too.

> **⭐ Key point.** Intuitionistic truth is like *open-set* truth: there can be boundary cases that are neither verified in nor verified out. Classical logic is the special case where there are no boundaries.

### Semantics II: Kripke models

Saul Kripke (1965) gave another, very intuitive semantics. Picture **states of knowledge** that grow over time. A **Kripke model** is a collection of "worlds" ordered by "can later become", where once a fact is known it stays known.

- *P* ∧ *Q* holds at a world if both hold there.
- *P* ∨ *Q* holds at a world if one of them holds *there*.
- *P* → *Q* holds at a world if at *every later* world where *P* holds, *Q* also holds.
- ¬*P* holds at a world if *P* holds at *no later* world (it will never be established).

**Counter-model to excluded middle:** two worlds, *w*₀ ≤ *w*₁. *P* is not known at *w*₀ but becomes known at *w*₁.
- At *w*₀: *P* doesn't hold (not yet known). ¬*P* doesn't hold either (because *P* *will* hold later at *w*₁).
- So *P* ∨ ¬*P* fails at *w*₀.

That is a precise picture of an open problem: not yet solved, but not refuted either, because it may be solved later.

> **🔗 Bridge.** Kripke models and Heyting algebras both turn out to be special cases of **topos theory**, a branch of category theory (Chapter 30) in which every topos has an internal intuitionistic logic. And the "growing knowledge" picture is close to the way programming-language researchers model state and memory. The deep reason intuitionistic logic keeps reappearing in computer science is that **computation is about what has been established so far**, not about timeless truth.

> **🧩 Running example.** Why does even-or-odd hold even in Kripke models, where excluded middle can fail? Because it is not an instance of "*P* ∨ ¬*P* for an unknown *P*": it is *proved by induction*, and the proof decides the case at every world. In Kripke terms, there is no world where "*n* is even" is undetermined — it is settled from the start. Excluded middle fails only for propositions whose truth can still "arrive later", like an unsolved conjecture.

---

## Chapter 16. Bridges between classical and intuitionistic logic

It might seem that classical and intuitionistic logic are rival camps. In fact they are tightly linked, and understanding the links is what lets Lean mix them comfortably.

### The double-negation translation

In 1933 Gödel and Gentzen independently found a way to translate any classical formula *P* into a formula *P*ᴺ such that:

  *P* is classically provable ⟺ *P*ᴺ is intuitionistically provable.

Roughly, the translation puts ¬¬ in front of atomic formulas, disjunctions, and existentials (and translates ∨ and ∃ into ¬(¬… ∧ ¬…) and ¬∀¬ forms). For propositional logic there is an even simpler result, **Glivenko's theorem** (1929): *P* is a classical tautology ⟺ ¬¬*P* is intuitionistically provable.

> **⭐ Key point.** Classical logic can be **embedded** in intuitionistic logic. Intuitionistic logic is not weaker in what it can *say*; it is *finer*: it distinguishes *P* (constructive) from ¬¬*P* ("classically true"), whereas classical logic collapses them. A consequence: classical arithmetic is consistent if intuitionistic arithmetic is, because a classical contradiction would translate into an intuitionistic one.

### Decidable propositions are classical

Excluded middle is not *forbidden* intuitionistically — it is just not *free*. For many propositions you can **prove** *P* ∨ ¬*P*: for example, for any natural numbers *m* and *n*, "*m* = *n* ∨ *m* ≠ *n*" is provable, because there is an algorithm comparing them. Such propositions are called **decidable**.

In Lean, this is the `Decidable` type class: a proposition with an algorithm deciding it. For decidable propositions you may use case analysis and proof by contradiction freely, *constructively*.

```lean
-- syntax: `example` is a theorem without a name (used for illustrations). ≠ is typed \ne.
example (m n : Nat) : m = n ∨ m ≠ n := by
  -- syntax: `by_cases h : P` splits the proof into two goals: one with h : P, one with h : ¬P.
  by_cases h : m = n       -- legal: equality of naturals is decidable
  -- syntax: `·` (typed \.) focuses on the next goal. `exact t` says "t is exactly the proof".
  · exact Or.inl h
  · exact Or.inr h
```

> **⭐ Key point.** The constructive mathematician's version of the classical world: **classical reasoning is fine exactly where you can decide.** Arithmetic on finite data is decidable; statements quantifying over infinite sets or real numbers often are not.

### When each logic is appropriate

| Situation | Better fit |
|---|---|
| Want to extract a program from a proof | Intuitionistic |
| Reasoning about computation, effects, or knowledge | Intuitionistic |
| Formalizing existing mainstream mathematics | Classical |
| Proofs involving infinite objects without algorithms | Classical |
| Proving a negation, or anything about decidable properties | Both agree |

### How Lean combines them

Lean's core logic is intuitionistic. Classical reasoning becomes available by importing the axiom of choice, from which Lean *proves* excluded middle (`Classical.em`). A Lean proof that uses `Classical.em` still type-checks; it just cannot be *run* to compute an answer that depends on the undecided case. Lean marks such definitions `noncomputable`.

> **🔗 Bridge.** This is a recurring architectural pattern: **a constructive core, with classical principles added as axioms on top.** It keeps the trusted kernel simple and computational, while letting users opt in to classical convenience. The core logic itself comes from Curry–Howard — the subject of the next part.

> **🧩 Running example.** Our theorem lives entirely in the constructive core: no axioms are needed, and `#print axioms even_or_odd` in Lean confirms it does not use `Classical.choice`. (Some arithmetic tactics such as `omega` may use `propext` internally, which is harmless for computation.) Because parity is *decidable*, case splitting on "is *n* even?" is always allowed constructively — this is the "classical reasoning is fine where you can decide" principle in action.

---

# Part V — The Great Correspondence

## Chapter 17. Curry–Howard: propositions as types

### The discovery

Three observations, made years apart by different people, turned out to be one:

1. **Curry (1934, 1958):** the types of certain basic combinators (tiny functions) are exactly the axioms of the implicational fragment of intuitionistic logic. For example, the combinator K = λ*x*. λ*y*. *x* has type *A* → *B* → *A*, which is the logical axiom "*A* implies (*B* implies *A*)".
2. **Howard (1969, published 1980):** the derivations of natural deduction correspond one-to-one with terms of the typed λ-calculus, and Prawitz's proof normalization corresponds step-for-step with β-reduction.
3. **de Bruijn (1967) and Martin-Löf (1970s):** this can be extended to quantifiers using dependent types, and used as the basis of a working proof checker (de Bruijn's **Automath**) and a foundation of constructive mathematics (Martin-Löf type theory).

The combined insight is called the **Curry–Howard correspondence** (or isomorphism), also **propositions-as-types** and **proofs-as-programs**.

### The dictionary

| Logic | Type theory | Programming |
|---|---|---|
| Proposition *P* | Type *P* | Specification |
| Proof of *P* | Term *t* : *P* | Program meeting the spec |
| *P* is provable | *P* is inhabited (has an element) | The spec can be implemented |
| *P* ∧ *Q* | Product type *P* × *Q* | Pair / record / struct |
| *P* ∨ *Q* | Sum type *P* ⊕ *Q* | Tagged union / enum with data |
| *P* → *Q* | Function type *P* → *Q* | Function |
| ⊤ (true) | Unit type (one element) | `()`, a trivial value |
| ⊥ (false) | Empty type (no elements) | A type with no values |
| ¬*P* | *P* → Empty | A function that can never be called |
| ∀*x* : *A*, *P*(*x*) | Dependent function type Π(*x* : *A*), *P*(*x*) | Function whose output type depends on input |
| ∃*x* : *A*, *P*(*x*) | Dependent pair type Σ(*x* : *A*), *P*(*x*) | Value bundled with evidence about it |
| *a* = *b* | Identity type Id(*a*, *b*) | (proof that two values are equal) |
| Assumption (hypothesis) | Variable in the context | Function parameter |
| Introduction rule | Constructor | Building data |
| Elimination rule | Destructor / pattern match / application | Using data |
| Modus ponens | Function application | Calling a function |
| Discharging an assumption | λ-abstraction | Defining a function |
| Proof normalization (removing detours) | β-reduction | Running the program |
| Normal proof | Value in normal form | Fully evaluated result |
| Consistency (⊥ unprovable) | Empty type is uninhabited | No closed program of the empty type |
| Induction | Recursion | Recursive function |

> **⭐ Key point.** Curry–Howard is not a loose analogy. It is a precise, rule-for-rule correspondence: every natural deduction rule *is* a typing rule; every proof *is* a typed term; every proof simplification *is* a computation step. Logic and typed programming are **one subject viewed from two sides**.

### Worked examples

Each example is simultaneously a theorem, a proof, and a program.

**1. *P* → *P*.** The proof: assume *P*, conclude *P*. The program: the identity function.

```lean
-- syntax: between propositions, the function arrow → is read "implies".
theorem self_imp (P : Prop) : P → P := fun p => p
```

**2. *P* ∧ *Q* → *Q* ∧ *P*.** Proof: from a pair of proofs, form the swapped pair. Program: swap.

```lean
-- syntax: ∧ (typed \and) is "and".
theorem and_swap (P Q : Prop) : P ∧ Q → Q ∧ P :=
  -- syntax: ⟨a, b⟩ (typed \< and \>) builds a pair-like value; in `fun ⟨p, q⟩ => …`
  --   the same brackets take the input apart into its two pieces.
  fun ⟨p, q⟩ => ⟨q, p⟩
```

**3. *P* ∨ *Q* → *Q* ∨ *P*.** Proof by cases. Program: pattern match on the tag and flip it.

```lean
-- syntax: theorems can be proved by pattern matching too: one `|` line per way the
--   input (here a proof of P ∨ Q) could have been built.
theorem or_swap (P Q : Prop) : P ∨ Q → Q ∨ P
  | Or.inl p => Or.inr p
  | Or.inr q => Or.inl q
```

**4. Transitivity: (*P* → *Q*) → (*Q* → *R*) → (*P* → *R*).** Program: function composition.

```lean
theorem imp_trans (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) :=
  -- syntax: `fun f g p => …` takes several inputs at once (short for fun f => fun g => fun p => …).
  fun f g p => g (f p)
```

**5. Currying: (*P* ∧ *Q* → *R*) ↔ (*P* → *Q* → *R*).** Program: `curry` and `uncurry`, standard functions in every functional language.

```lean
-- syntax: ↔ (typed \iff) is "if and only if"; its proof is a pair ⟨left-to-right, right-to-left⟩.
theorem curry_iff (P Q R : Prop) : (P ∧ Q → R) ↔ (P → Q → R) :=
  ⟨fun f p q => f ⟨p, q⟩, fun g ⟨p, q⟩ => g p q⟩
```

**6. Contradiction gives anything: ⊥ → *P*.** Program: pattern match on a value of the empty type — there are *no cases*, so there is nothing to write.

```lean
-- syntax: `nomatch h` is a pattern match with zero cases; it is allowed because a proof
--   of False could not have been built in any way.
theorem ex_falso (P : Prop) : False → P := fun h => nomatch h
```

**7. Modus tollens: (*P* → *Q*) → ¬*Q* → ¬*P*.** Since ¬*Q* is *Q* → False, this is composition again!

```lean
theorem modus_tollens (P Q : Prop) : (P → Q) → ¬Q → ¬P :=
  fun f nq p => nq (f p)
```

Notice that examples 4 and 7 are *the same program*. Two theorems that look different in logical notation are one function. Curry–Howard often reveals that seemingly different facts are really the same.

### Normalization is evaluation

Suppose you prove *P* ∧ *Q*, and then immediately use ∧E₁ to get *P*. As a program: `(⟨p, q⟩).1`, which *evaluates* to `p`. The detour in the proof is the redundant computation in the program, and removing it is running the program.

Similarly, proving *P* → *Q* by →I (writing `fun x => body`) and then immediately applying it to a proof `a` of *P* (→E) is `(fun x => body) a`, which β-reduces to `body[x := a]`. **Gentzen's and Prawitz's proof normalization is Church's β-reduction.**

> **🔗 Bridge.** This immediately explains several facts from earlier chapters, which now become *one* fact:
> - The STLC is strongly normalizing (Chapter 11) ⟺ intuitionistic propositional logic proofs normalize (Chapter 13).
> - Normalization implies consistency (Chapter 13) ⟺ there is no closed, normal term of the empty type.
> - Non-terminating programs would be fake proofs (Chapter 9) ⟺ a looping term can be given any type, including False.
> - The untyped λ-calculus is inconsistent as a logic (Chapter 10) ⟺ it has non-normalizing terms like Ω.

> **🧩 Running example.** Read our induction proof as a program. Its input is *n*; its output is a **tag** (left = even, right = odd) **plus a witness** *m*. Running it on 7 produces "right, *m* = 3" (because 7 = 3 + 3 + 1). So *the proof that every number is even or odd* **is** *the program that halves a number and reports the remainder*. Normalizing the proof at 7 is executing the program on 7. Appendix A writes this out as the Lean function `halve`.

### Why Curry–Howard yields intuitionistic logic

Every proof under Curry–Howard is a program, and programs *construct* their outputs. A program of type *P* ∨ ¬*P*, for an arbitrary *P*, would have to *decide*, for every possible proposition, which side holds — a universal decision procedure, which does not exist. So excluded middle has no program, and pure Curry–Howard gives exactly intuitionistic logic.

> **⭐ Key point.** Brouwer's philosophical constraint ("only constructions count") and the engineering constraint ("only programs count") are the **same constraint**. That is why a philosophical movement from the 1910s supplies the logic of programming languages and proof assistants today.

### What a type checker is, now

Under Curry–Howard, a **type checker is a proof checker**. Checking that `fun ⟨p, q⟩ => ⟨q, p⟩` has type `P ∧ Q → Q ∧ P` is checking a proof that conjunction commutes. This is the entire architectural idea of Lean, Rocq, and Agda: **write the proof as a program; let the type checker verify it.** The trust you place in a theorem reduces to trust in a (small) type checker.

---

## Chapter 18. Classical logic and control

### Is classical logic computational at all?

For twenty years after Howard, it was believed that Curry–Howard only works for intuitionistic logic. Then in 1990 Timothy Griffin made a surprising discovery: the classical principle of **double negation elimination** corresponds to a known programming feature — **control operators**, in particular `call/cc` ("call with current continuation") from the Scheme language. Its type is precisely **Peirce's law**:

  call/cc : ((*A* → *B*) → *A*) → *A*

### What call/cc does, intuitively

A **continuation** is "the rest of the computation" — what the program will do with a value once it has it. `call/cc` grabs the current continuation and hands it to you as a function. Calling it later *jumps back* to that point, abandoning whatever you were doing — like an exception or a `return` from deep inside a loop.

Classical proofs, read computationally, **backtrack**. Consider "*P* ∨ ¬*P*" as a program:

1. It first *claims* ¬*P* — it hands you a function expecting a proof of *P*.
2. If you ever actually call that function with a real proof *p* of *P*, the program **rewinds time** to step 1, changes its mind, and says "*P*, and here is your *p*."

Since you could only have produced *p* if you had one, the program never gets caught lying. It is a "bluffing" proof: it commits to an answer, and switches if challenged with evidence. That is perfectly computational — but the answer you get depends on the interaction, and you cannot simply "read off" a witness up front.

> **⭐ Key point.** Classical logic *does* have computational content, but it is the content of **control effects** (jumps, exceptions, backtracking), not of pure functions. Intuitionistic logic corresponds to pure functional programming; classical logic corresponds to functional programming with `call/cc`. This refined the old picture "classical = non-computational" into "classical = computational with side effects".

### Consequences

- The **λμ-calculus** (Michel Parigot, 1992) and related systems give classical logic a full Curry–Howard treatment.
- The double-negation translation of Chapter 16 corresponds to the **continuation-passing style (CPS) transformation** compilers use. Translating a classical proof into an intuitionistic one is compiling a program with jumps into one without them.
- **Program extraction from classical proofs** is possible in some cases (Friedman's A-translation; Kreisel's "no-counterexample" interpretation; work by Krivine on "classical realizability").

> **🔗 Bridge.** These ideas explain *why* Lean can be classical without breaking: classical axioms in Lean are opaque constants with no computation rule, so the kernel never needs to "run" them. The `noncomputable` marker in Lean is the visible trace of this. In a system like Rocq or Agda, by contrast, people often avoid classical axioms to preserve extraction; Lean's mathematical community chose convenience instead. Both choices are coherent once you understand this chapter.

> **🧩 Running example.** If we proved even-or-odd *classically* (via `Classical.em`), Lean would still accept it as a theorem, but a function built from that proof to compute the half would have to be marked `noncomputable`: there is no algorithm hidden inside `Classical.choice` to run. Our constructive proof has no such marker — which is exactly the difference between "true" and "true, and here is how to compute it".

---

## Chapter 19. Isomorphisms, the arithmetic of types, and a first look at categories

### What "isomorphic" means

Two structures are **isomorphic** (from Greek: "equal shape") if there are maps back and forth between them that are inverse to each other and respect the structure. For plain types (no extra structure), *A* ≅ *B* means there are functions *f* : *A* → *B* and *g* : *B* → *A* with *g*(*f*(*a*)) = *a* and *f*(*g*(*b*)) = *b*. Isomorphic things are interchangeable for every purpose that only depends on the structure.

> **⭐ Key point.** Mathematics constantly treats isomorphic things as "the same". The fractions 1/2 and 2/4, the set {red, green} and the set {0, 1} as two-element sets, a group and its copy under renaming — mathematicians freely swap isomorphic objects. Formal foundations must decide how seriously to take this habit, and the answer is one of the biggest differences between ZFC, ordinary type theory, and homotopy type theory.

### The isomorphisms of Curry–Howard

The word "isomorphism" in "Curry–Howard isomorphism" refers to a correspondence between two *systems*: there is a translation from proofs to terms and back, inverse to each other, which preserves the structure (rules ↔ typing rules, normalization ↔ reduction). It is a meta-level isomorphism: between *logic* and *type theory* as wholes.

Lambek (1970s) extended this to a third system: **Cartesian closed categories** (Chapter 30). The result is the **Curry–Howard–Lambek correspondence**:

```
        Intuitionistic logic
          (propositions, proofs)
              ╱          ╲
             ╱            ╲
   Typed λ-calculus ──── Cartesian closed categories
   (types, programs)      (objects, morphisms)
```

Each corner is a different way of saying the same thing. Logicians, programmers, and category theorists had independently been studying one structure.

### The arithmetic of types

For *finite* types, count the elements: write |*A*| for the number of elements of *A*. Then:

| Type | Number of elements | Arithmetic |
|---|---|---|
| Empty | 0 | 0 |
| Unit | 1 | 1 |
| Bool | 2 | 2 |
| *A* ⊕ *B* | \|*A*\| + \|*B*\| | sum |
| *A* × *B* | \|*A*\| × \|*B*\| | product |
| *A* → *B* | \|*B*\|^\|*A*\| | exponent |

The function type gets an *exponent*: a function from a 3-element type to Bool chooses one of 2 values for each of 3 inputs, giving 2³ = 8 functions. (This is why the power set of a set with *n* elements has 2ⁿ elements: a subset is a function to Bool.)

Now every law of school algebra becomes a **type isomorphism** — and, via Curry–Howard, a **logical equivalence**:

| Algebra | Type isomorphism | Logical equivalence |
|---|---|---|
| *a* × *b* = *b* × *a* | *A* × *B* ≅ *B* × *A* | *P* ∧ *Q* ↔ *Q* ∧ *P* |
| *a* + 0 = *a* | *A* ⊕ Empty ≅ *A* | *P* ∨ ⊥ ↔ *P* |
| *a* × 1 = *a* | *A* × Unit ≅ *A* | *P* ∧ ⊤ ↔ *P* |
| *a* × 0 = 0 | *A* × Empty ≅ Empty | *P* ∧ ⊥ ↔ ⊥ |
| *a* × (*b* + *c*) = *a* × *b* + *a* × *c* | *A* × (*B* ⊕ *C*) ≅ (*A* × *B*) ⊕ (*A* × *C*) | distributivity of ∧ over ∨ |
| *c*^(*a*×*b*) = (*c*^*b*)^*a* | (*A* × *B*) → *C* ≅ *A* → (*B* → *C*) | **currying** |
| *c*^(*a*+*b*) = *c*^*a* × *c*^*b* | (*A* ⊕ *B*) → *C* ≅ (*A* → *C*) × (*B* → *C*) | (*P* ∨ *Q* → *R*) ↔ (*P* → *R*) ∧ (*Q* → *R*) |
| (*b* × *c*)^*a* = *b*^*a* × *c*^*a* | *A* → (*B* × *C*) ≅ (*A* → *B*) × (*A* → *C*) | (*P* → *Q* ∧ *R*) ↔ (*P* → *Q*) ∧ (*P* → *R*) |
| *a*^1 = *a* | Unit → *A* ≅ *A* | (⊤ → *P*) ↔ *P* |
| *a*^0 = 1 | Empty → *A* ≅ Unit | (⊥ → *P*) ↔ ⊤ — ex falso |
| *a*² = *a* × *a* | Bool → *A* ≅ *A* × *A* | — |

> **⭐ Key point.** School algebra, type isomorphisms, and logical equivalences are **three views of one structure**. The exponential law *c*^(*a*·*b*) = (*c*^*b*)^*a* is currying is the logical equivalence (*P* ∧ *Q* → *R*) ↔ (*P* → *Q* → *R*). When you see one, look for the other two.

A subtle but important difference: a logical equivalence only says each side *implies* the other. A type isomorphism says more — the back-and-forth maps are *mutually inverse*. Two propositions can be logically equivalent while the corresponding types are not isomorphic (for example *P* and *P* ∧ *P* are equivalent as propositions, but Bool and Bool × Bool are not isomorphic as types: 2 ≠ 4). Logic only cares *whether* there is a proof; type theory also cares *which* proof. This distinction — **proof relevance** — becomes crucial in dependent type theory and homotopy type theory.

### Where isomorphisms are used in theorem proving

1. **Curry–Howard itself** — the whole architecture of proof assistants.
2. **Transporting results.** If you prove a theorem about one representation of a structure (say, binary numbers) and you have an isomorphism to another (unary numbers), you want the theorem for free. Lean's Mathlib provides `Equiv` (type isomorphisms, written `A ≃ B`) and many tools to move results along them. Doing this automatically is an active research area ("transfer", "transport").
3. **Algebraic structures.** Mathlib's `MulEquiv`, `RingEquiv`, `LinearEquiv`, etc. are isomorphisms that preserve structure; much of algebra is classifying things "up to isomorphism".
4. **Data refinement.** Proving a fast implementation correct by relating it to a simple specification type — often via an isomorphism or a weaker "simulation" relation. (This repository's twin labs do exactly this between generated hardware models and clean Lean specifications.)
5. **Univalence.** Homotopy type theory makes the slogan "isomorphic things are the same" into an axiom, so transport along isomorphisms is automatic (Chapter 31).

### A first look at categories

A **category** is a collection of *objects* and *arrows* (morphisms) between them, with composition and identities, such that composition is associative. Examples:

- Objects = sets, arrows = functions.
- Objects = types, arrows = programs (terms of function type).
- Objects = propositions, arrows = proofs of implications (*P* → *Q*).

In a category, *A* ≅ *B* means there are arrows *f* : *A* → *B* and *g* : *B* → *A* composing to identities — the general definition of isomorphism. Category theory is the language in which "same structure, different encoding" is expressed most naturally, and it is why it has become the lingua franca connecting logic, type theory, and programming. Chapter 30 returns to it.

> **🔗 Bridge.** So far we have propositions-as-types for propositional logic. But mathematics needs quantifiers — "for all *n*", "there exists *x*" — and propositions that *depend on values*, like "*n* is even". In simple type theory, types cannot depend on values. To get all of mathematics into the Curry–Howard correspondence, we need **dependent types** — Part VI.

> **🧩 Running example.** Our theorem cannot even be *stated* in propositional logic or simple types: it says "for **every** *n*, **there exists** *m* …", and its predicate "Even" depends on the value *n*. Next we let types depend on values, and "Even 4" becomes a type whose elements are proofs that 4 is even (for example, the witness 2 with a proof of 4 = 2 + 2).

---

# Part VI — Dependent Type Theory

## Chapter 20. Dependent types: Π and Σ

### Types that depend on values

In simple type theory, types and values live in separate worlds: `Nat → Bool` is a type, `3` is a value, and a type can never mention a value. **Dependent types** remove this wall. A type may depend on a value:

- `Vector Nat n` — lists of natural numbers of length exactly *n*. `Vector Nat 3` and `Vector Nat 4` are different types.
- `Fin n` — the natural numbers less than *n*. `Fin 3` has exactly three elements: 0, 1, 2.
- `IsEven n` — a *proposition* (therefore a type) depending on the number *n*. `IsEven 4` has a proof; `IsEven 5` has none.

The last example is the key. A predicate *P*(*x*) is a **family of types** indexed by *x*. Once types can depend on values, predicates fit into Curry–Howard.

### Π-types: dependent functions

A **dependent function** takes an input *x* : *A* and returns an output whose *type* depends on *x*. Its type is written

  Π(*x* : *A*), *B*(*x*)  — in Lean: `(x : A) → B x`, or `∀ x : A, B x`.

Example: a function that, for each *n*, returns the zero vector of length *n*: `zeros : (n : Nat) → Vector Nat n`. The output type changes with the input.

Under Curry–Howard: a proof of **∀*x* : *A*, *P*(*x*)** is a function taking any *x* and returning a proof of *P*(*x*) — exactly the BHK clause. So

> **⭐ Key point.** **∀ is Π.** A proof of a universal statement is a dependent function. And the ordinary function type *A* → *B* is just the special case of Π where *B* does not depend on *x*. That is why Lean's `intro` tactic handles both → and ∀: they are one construct.

### Σ-types: dependent pairs

A **dependent pair** is a pair (*a*, *b*) where the *type* of the second component depends on the first. Its type is written

  Σ(*x* : *A*), *B*(*x*)  — in Lean: `(x : A) × B x`, or with `Σ`.

Example: `Σ (n : Nat), Vector Nat n` — "a length *n* together with a vector of that length", i.e. a list of any length that knows its length.

Under Curry–Howard: a proof of **∃*x* : *A*, *P*(*x*)** is a pair of a witness *a* and a proof of *P*(*a*) — the BHK clause again.

> **⭐ Key point.** **∃ is Σ.** And the ordinary product *A* × *B* is the special case of Σ where *B* does not depend on *x*. So: ∀ generalizes →, ∃ generalizes ∧. Dependent type theory has just two binding type formers, and together they express all of predicate logic.

### Subsets as Σ-types

In set theory, {*x* ∈ *A* | *P*(*x*)} is a subset. In type theory, the analogue is the type of pairs (*x*, proof that *P*(*x*)):

```lean
-- syntax: `{ n : Nat // P n }` is a subtype: elements are pairs ⟨n, proof of P n⟩.
--   `%` is remainder after division, so `n % 2 = 0` says n is even.
def Evens := { n : Nat // n % 2 = 0 }   -- a "subtype": numbers bundled with a proof
example : Evens := ⟨4, rfl⟩              -- 4, plus the proof that 4 % 2 = 0
```

An element of a subtype is not "an element of *A* that happens to satisfy *P*"; it is *a pair* of an element and its certificate. This is a characteristic difference from set theory: membership in a subset is a *property*; inhabiting a subtype requires *evidence*.

### The type-theoretic axiom of choice is a theorem

Recall the axiom of choice (Chapter 8): if for every *x* there is some *y* with *R*(*x*, *y*), there is a function picking such a *y* for each *x*. In constructive type theory with Σ:

  (Π(*x* : *A*), Σ(*y* : *B*), *R*(*x*, *y*)) → Σ(*f* : *A* → *B*), Π(*x* : *A*), *R*(*x*, *f*(*x*))

is **provable** — in one line. Given a function *h* that returns pairs, define *f*(*x*) := first component of *h*(*x*); the proof that *R*(*x*, *f*(*x*)) is the second component.

```lean
-- syntax: several implicit inputs can share one pair of braces: {A B : Type}.
--   A long heading may continue on indented lines.
theorem type_choice {A B : Type} {R : A → B → Prop}
    -- syntax: `(x : A) → T x` is a dependent function type: the output type mentions x.
    (h : (x : A) → { y : B // R x y }) :
    -- syntax: `∀ x, …` (∀ typed \forall) is "for all x".
    { f : A → B // ∀ x, R x (f x) } :=
  -- syntax: `.val` and `.property` take the two parts out of a subtype element.
  ⟨fun x => (h x).val, fun x => (h x).property⟩
```

> **⭐ Key point.** When "∃" means Σ, a proof of "for every *x* there exists *y*" *already contains* the choice function, so choice is free. The set-theoretic axiom of choice is controversial precisely because, there, "exists" carries no witness. Here we see the classical/constructive divide and the set/type divide line up perfectly.

There is a subtlety in Lean. Lean has *two* versions of "exists": `Σ`/subtypes (in `Type`, data you can compute with) and `∃` (in `Prop`, a proposition). Because Lean's `Prop` is *proof-irrelevant* (Chapter 24), you may **not** extract the witness from a proof of `∃` to build data. So for Lean's `∃`, the choice principle is *not* free — it is exactly what the axiom `Classical.choice` provides. The free version holds for Σ, the axiom is needed for ∃.

> **🔗 Bridge.** This "two kinds of existence" design in Lean is a deliberate compromise between constructive and classical mathematics. It is explained in Chapter 24, and it is the reason Mathlib can be classical while Lean remains a programming language.

> **🧩 Running example.** Lean offers our theorem in two flavours. The **`Prop` flavour**: `∀ n, Even n ∨ Odd n` with `∃` inside `Even` — a proposition; you may *use* it in proofs but you may not extract the half *m* as data. The **`Type` flavour**: `(n : Nat) → {m // n = m + m} ⊕ {m // n = m + m + 1}` — the same proof, written with subtypes and `⊕`, is now a *function* you can `#eval`: `half 7 = 3`. Same mathematics, two homes: one for truth, one for computation.

---

## Chapter 21. Martin-Löf type theory

### Per Martin-Löf's project

Swedish logician Per Martin-Löf developed, from 1971 to the mid-1980s, a full foundation of constructive mathematics based on dependent types: **Martin-Löf type theory (MLTT)**, also called intuitionistic type theory. His goal was philosophical — a precise account of Brouwer and Bishop's constructive mathematics — but MLTT became the direct ancestor of Agda, the NuPRL system, and (with modifications) Rocq and Lean.

### Judgments, not just propositions

MLTT is built from **judgments** — the basic acts of assertion:

1. Γ ⊢ *A* type — "*A* is a well-formed type" (in context Γ).
2. Γ ⊢ *a* : *A* — "*a* is an element of type *A*".
3. Γ ⊢ *A* ≡ *B* type — "*A* and *B* are the same type by definition".
4. Γ ⊢ *a* ≡ *b* : *A* — "*a* and *b* are the same element by definition".

> **⭐ Key point.** A **judgment** is not a proposition. "*a* : *A*" is not something you prove or disprove *inside* the theory; it is a fact *about* the syntax, checked by the type checker. Compare set theory, where "*a* ∈ *A*" is an ordinary proposition you can negate, put in an "or", and so on. This difference — typing is a judgment, membership is a proposition — is perhaps the single most important structural contrast between the two foundations (Chapter 25).

### The four kinds of rules

Every type former in MLTT is defined by rules of exactly four kinds. This uniform recipe is one of the theory's great strengths.

1. **Formation** — when is this a type? ("If *A* and *B* are types, so is *A* × *B*.")
2. **Introduction** — how do you build elements? ("If *a* : *A* and *b* : *B*, then (*a*, *b*) : *A* × *B*.") These are the *constructors*.
3. **Elimination** — how do you use elements? ("If *p* : *A* × *B*, then fst *p* : *A*.") These are *destructors* or *recursors*.
4. **Computation** (β-rules) — what happens when you eliminate something just introduced? ("fst (*a*, *b*) ≡ *a*.") Often also **uniqueness** (η-rules): ("*p* ≡ (fst *p*, snd *p*)").

Compare Gentzen's natural deduction: introduction and elimination rules, plus the harmony principle that eliminations undo introductions. The computation rules *are* Gentzen's detour reductions. MLTT is natural deduction with the proofs written down as terms, extended to all of mathematics.

> **🔗 Bridge.** The four-rule recipe is how Lean's `inductive` command works: you write the formation (the type's name and parameters) and the introduction rules (the constructors); Lean *automatically generates* the elimination rule (the recursor) and its computation rules. Every user-defined type in Lean is a new MLTT-style type former, created on demand.

> **🧩 Running example.** For our predicate `Even n := ∃ m, n = m + m`, the four kinds of rule are: **formation** — for each `n : Nat`, `Even n` is a proposition; **introduction** — from a witness `m` and a proof `n = m + m`, build a proof of `Even n`; **elimination** — from a proof of `Even n`, you may reason with some `m` satisfying `n = m + m` (the `obtain ⟨m, hm⟩` step); **computation** — eliminating a just-introduced proof gives back that `m` and its proof.

### The basic types of MLTT

| Type | Logical reading | Elements |
|---|---|---|
| 𝟘 (Empty) | ⊥ | none |
| 𝟙 (Unit) | ⊤ | ⋆ |
| 𝟚 (Bool) | — | true, false |
| *A* + *B* | *A* ∨ *B* | inl *a*, inr *b* |
| Π(*x* : *A*), *B*(*x*) | ∀*x*, *B*(*x*) | λ*x*. *b* |
| Σ(*x* : *A*), *B*(*x*) | ∃*x*, *B*(*x*) | (*a*, *b*) |
| ℕ | — | 0, succ *n* |
| Id_*A*(*a*, *b*) | *a* = *b* | refl |
| *U* (universe) | — | (codes for) types |

### Universes: the type of types

To say "for every type *A*, …" we need a type whose elements are types: a **universe**. Can we just have a type `Type` with `Type : Type`?

Martin-Löf's first version (1971) did exactly that. In 1972 Jean-Yves Girard showed it is **inconsistent** — **Girard's paradox**, a type-theoretic version of the Burali-Forti paradox (the "set of all ordinals"), which is yet another diagonal argument. `Type : Type` is the type-theory analogue of "the set of all sets".

The fix is a **hierarchy of universes**:

  Type₀ : Type₁ : Type₂ : …

Each universe contains the types "smaller" than it, but not itself. This is Russell's ramified hierarchy reborn, now for types instead of sets.

> **⭐ Key point.** Every foundation must handle the "collection of everything" problem. ZFC: there is no set of all sets (proper classes are outside the theory). Type theory: there is no type of all types (there is always a bigger universe). **The same diagonal argument forces the same structural move in both.** In Lean you see this directly as `Type`, `Type 1`, `Type 2`, … and universe variables `Type u`.

### Predicativity

MLTT is **predicative**: a type in universe Typeᵢ may only quantify over types in universes up to Typeᵢ, never over a universe containing itself. "Impredicative" definitions — defining something by quantifying over a collection that includes the thing being defined — are what Russell and Poincaré blamed for the paradoxes. We will see that Lean (and Rocq) deliberately allow *one* controlled form of impredicativity, for propositions (Chapter 24).

### Intensional and extensional MLTT

Martin-Löf considered two versions:

- **Extensional MLTT:** if you can *prove* *a* = *b*, then *a* ≡ *b* definitionally. Convenient — but type checking becomes **undecidable** (checking a judgment might require finding a proof).
- **Intensional MLTT:** definitional equality (≡) is decided by computation alone; provable equality (=) is a separate, weaker notion. Type checking is **decidable**.

> **⚖️ Why this choice?** Proof assistants overwhelmingly choose *intensional* type theory, because a proof checker must be able to *decide* whether a proof is correct. If checking could require unbounded search, the "checking is easy" guarantee from Chapter 7 would be lost. The cost is that two notions of equality must be juggled — the topic of Chapter 23 — which is the single most common source of friction for Lean beginners ("why won't `rfl` work here?").

---

## Chapter 22. Inductive types: recursion and induction are one thing

### Defining a type by its constructors

An **inductive type** is the type *freely generated* by its constructors: its elements are exactly the things you can build with the constructors, all distinct, and nothing else. The natural numbers:

```lean
inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat
```

"Freely generated" packs in several facts: zero ≠ succ *n*; succ is injective; and *every* natural number is reached from zero by finitely many succs. That last fact is induction.

### The recursor

From this definition, Lean generates the **recursor** `Nat.rec`, the elimination rule of the type. Simplified, its type is:

```lean
-- syntax: this is a type signature (a description), not code to run.
--   `{motive : Nat → Sort u} →` is an implicit input inside a type. `Sort u` means
--   "a universe of level u": u can be any level, so motive may produce data or proofs.
Nat.rec : {motive : Nat → Sort u} →
          motive Nat.zero →                                  -- base case
          ((n : Nat) → motive n → motive (Nat.succ n)) →      -- step case
          (t : Nat) → motive t                                -- result for every t
```

with computation rules:

- `Nat.rec z s zero ≡ z`
- `Nat.rec z s (succ n) ≡ s n (Nat.rec z s n)`

The `motive` says what you are building for each *n*. Now watch what happens with two different motives:

**Motive constant, a data type (say `motive n := Nat`):** the recursor becomes primitive recursion — the way to **define functions**. Addition is `fun m n => Nat.rec m (fun _ r => succ r) n`.

**Motive a proposition (say `motive n := 0 + n = n`):** the recursor becomes — read the type —
*"if P(0), and for every n, P(n) → P(n+1), then for every t, P(t)."*
That is **mathematical induction**.

> **⭐ Key point.** **Recursion and induction are the same operation.** Induction is recursion whose output is a *proof*; recursion is induction whose output is *data*. The only difference is the motive. Curry–Howard plus dependent types make the oldest proof technique in mathematics into an ordinary function — and every inductive type you define gets its own induction principle for free.

> **🔗 Bridge.** This is the promise made in Chapters 2 and 4, now kept. It also explains why proving things about a recursive function is usually done by induction *following the same structure as the function's definition*: you are running the same recursor twice, once to compute and once to prove. Lean's `induction` tactic and its `functional induction` feature make this explicit.

> **🧩 Running example.** Our two artefacts are now *literally* the same recursor with different motives. `isEven` is `Nat.rec` with motive `fun _ => Bool`: base `true`, step `fun _ b => !b`. `even_or_odd` is `Nat.rec` with motive `fun n => Even n ∨ Odd n`: base "0 is even", step "flip the case and adjust the witness". **Program and proof are two uses of one eliminator.**

### More inductive types

- **Booleans:** two constructors, no arguments. Recursor = if-then-else; induction = "check both cases".
- **Lists:** `nil` and `cons`. Induction on lists = prove for `[]`, and for `x :: xs` assuming for `xs`.
- **Logical connectives** are inductive types too! In Lean:

```lean
-- syntax: `inductive And (a b : Prop) : Prop` declares a type that is itself a proposition
--   (the `: Prop` after the parameters says where it lives).
-- syntax: `(left : a)` gives a constructor input a field name, here `left`.
inductive And (a b : Prop) : Prop where
  | intro (left : a) (right : b) : And a b     -- ∧I: the only way to build it

inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b                        -- ∨I₁
  | inr (h : b) : Or a b                        -- ∨I₂

-- syntax: an `inductive` with no `where` and no `|` lines has no constructors at all.
inductive False : Prop                          -- no constructors: no proof of ⊥

-- syntax: `{α : Sort u}` is an implicit input that can be any type or proposition.
inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p          -- ∃I: witness + proof
```

The *introduction rules of natural deduction are the constructors*; the *elimination rules are the generated recursors*. The empty type `False` has zero constructors, so its recursor has zero cases — which is why ex falso (Chapter 17, example 6) needs no code.

> **⭐ Key point.** In Lean, almost nothing in logic is built in. ∧, ∨, ∃, ⊥, ⊤, and even = are defined as ordinary inductive types. Only Π (functions/∀) and universes are primitive. The whole of logic is *library code* on top of a tiny core.

### Inductive families and inductive predicates

Inductive types can be indexed by values, producing **inductive families**:

```lean
-- syntax: `: Nat → Type` after the parameters makes Vec a *family* of types, one for
--   each number (the length). Each constructor says which member of the family it builds.
inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  -- syntax: `n` is not declared anywhere; Lean adds it automatically as an implicit input
  --   ("auto-bound implicit").
  | cons : α → Vec α n → Vec α (n + 1)
```

And predicates can be defined inductively, by listing the ways to prove them:

```lean
inductive IsEven : Nat → Prop where
  | zero : IsEven 0
  | add_two : IsEven n → IsEven (n + 2)
```

"*n* is even" means "*n* can be shown even by these rules". Proving `IsEven 4` means building `IsEven.add_two (IsEven.add_two IsEven.zero)`. Inductive predicates are how most relations (typing rules, operational semantics, reachability in a hardware model) are defined in proof assistants.

### The positivity restriction

Not every list of constructors is allowed. Consider:

```lean
inductive Bad where
  | mk : (Bad → False) → Bad     -- rejected by Lean
```

If this were allowed, you could prove `False`: from `mk f` you'd get `f : Bad → False`, and applying `f` to `mk f` itself is a self-application — the diagonal again, and essentially Russell's paradox and the Ω term in disguise. Lean enforces **strict positivity**: the type being defined may not appear to the left of an arrow in a constructor's arguments.

> **⭐ Key point.** Russell (sets), Church (λ-terms), Girard (universes), and the positivity check (inductive types) are four occurrences of one danger: **unrestricted self-reference**. Every safety condition in a proof assistant's kernel is ultimately a guard against a diagonal argument.

---

## Chapter 23. Equality

### Two kinds of "same"

In intensional type theory there are two notions of equality, and learning to tell them apart is a rite of passage.

**Definitional (judgmental) equality**, *a* ≡ *b*. The type checker can see that *a* and *b* are the same by *computing* — unfolding definitions and doing β-reductions. It is a judgment, not a proposition: you never prove it, the checker just checks it. `2 + 2 ≡ 4` holds definitionally in Lean (compute both sides).

**Propositional equality**, *a* = *b*. A *type* (proposition) whose elements are proofs that *a* and *b* are equal. You may need a real proof (induction, lemmas). `n + 0 = n` holds definitionally (by the definition of +); but `0 + n = n` for a *variable* *n* does not compute to anything, so it needs induction (Chapter 4).

```lean
example : 2 + 2 = 4 := rfl                  -- works: both sides compute to 4
example (n : Nat) : n + 0 = n := rfl        -- works: n + 0 unfolds to n by definition
example (n : Nat) : 0 + n = n := rfl        -- fails: 0 + n is stuck on the variable n
-- syntax: a proved theorem is used like a function: `Nat.zero_add n` applies the
--   library theorem zero_add to n, producing a proof of 0 + n = n.
example (n : Nat) : 0 + n = n := Nat.zero_add n  -- needs a proof by induction
```

> **⭐ Key point.** `rfl` succeeds exactly when the two sides are *definitionally* equal. When `rfl` fails on something "obviously true", the two sides are only *propositionally* equal and you need a lemma or induction. Which side of a definition the recursion is on decides what is definitional. This is the most practical fact about equality in Lean.

### The identity type

Propositional equality is itself an inductive family, with a single constructor:

```lean
inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a
```

"The only way to prove *a* = *b* is when *a* and *b* are (definitionally) the same thing." Its eliminator, called **J** or (in its simplest form) **substitution**, says: if *a* = *b* and *P*(*a*), then *P*(*b*). This is what the `rw` (rewrite) tactic uses: it replaces *a* by *b* inside a goal, justified by a proof of *a* = *b*.

### Puzzles that equality raises

Intensional MLTT leaves several natural principles **unprovable**:

1. **Function extensionality (funext):** if *f*(*x*) = *g*(*x*) for every *x*, then *f* = *g*. In set theory this is automatic (functions are their graphs, and extensionality of sets applies). In intensional type theory, two functions given by different *programs* need not be provably equal even if they agree everywhere.
2. **Propositional extensionality (propext):** if *P* ↔ *Q*, then *P* = *Q*.
3. **Uniqueness of identity proofs (UIP):** any two proofs of *a* = *b* are equal.

For decades people assumed UIP "should" hold. Then in 1994 Martin Hofmann and Thomas Streicher built a model of type theory — the **groupoid model** — in which UIP *fails*: there can be genuinely different proofs that two things are equal. In that model, types behave like spaces and proofs of equality like *paths* between points; two paths between the same points need not be the same path.

> **🔗 Bridge.** The Hofmann–Streicher discovery is the seed of **homotopy type theory** (Chapter 31). Vladimir Voevodsky later realized that if equality proofs are paths, then the natural axiom is not UIP but **univalence**: equality of types *is* isomorphism. Different proof assistants made different choices here: Lean adopts UIP (via proof irrelevance) and adds funext and propext; cubical Agda rejects UIP and makes univalence a theorem.

> **🧩 Running example.** How many proofs are there that 4 is even? As a *Σ-type* (data), `{m // 4 = m + m}` has exactly one element, *m* = 2 — and that is a fact about numbers. But the type `Even 4 ∨ Even 4` (silly, but legal) has two different elements, `inl` and `inr`, as data. In Lean's `Prop` these two proofs are definitionally *equal* (proof irrelevance); in HoTT they would be different paths. Which proofs count as "the same" is exactly the equality question this chapter is about.

### Lean's position on equality

Lean takes a pragmatic, classical-friendly line:

- **UIP holds definitionally**, because `Prop` is definitionally proof-irrelevant: any two proofs of the same proposition are definitionally equal (Chapter 24).
- **propext** is an axiom.
- **funext** is a *theorem*, derived from the quotient axiom `Quot.sound`.

Together these make Lean's equality behave much like set-theoretic equality, which suits classical mathematics in Mathlib.

---

## Chapter 24. The Calculus of Inductive Constructions and Lean's design

### From MLTT to the Calculus of Constructions

In 1985–88 Thierry Coquand and Gérard Huet introduced the **Calculus of Constructions (CoC)**, which combined dependent types with an **impredicative** universe of propositions, `Prop`: a proposition may quantify over *all* propositions, including itself. For example, `∀ P : Prop, P → P` is itself a `Prop`. (This is consistent: Girard's paradox strikes when a universe may contain or quantify over *itself as a whole*, as in `Type : Type`, but one impredicative universe of propositions at the bottom of the hierarchy is safe — provided, as we will see, that you cannot extract arbitrary data from proofs.)

Christine Paulin-Mohring and Coquand then added general inductive types, giving the **Calculus of Inductive Constructions (CIC)** (around 1989–90), the foundation of Coq (now Rocq). Lean, created by Leonardo de Moura at Microsoft Research in 2013 (Lean 4 released 2021, now developed by the Lean FRO), is based on a variant of CIC.

### Lean's universe hierarchy

```
  Sort 0  =  Prop       — propositions (impredicative, proof-irrelevant)
  Sort 1  =  Type       — ordinary data types: Nat, Bool, List Nat, …
  Sort 2  =  Type 1     — types of types: Type itself lives here
  Sort 3  =  Type 2
  …
```

`Prop : Type`, `Type : Type 1`, `Type 1 : Type 2`, and so on. Definitions can be **universe-polymorphic** (`Type u`), so you need not write the same definition once per level.

### The key design decisions, and why

**1. An impredicative `Prop`.**
*Why:* Mathematics constantly quantifies over all propositions or all subsets ("the intersection of all subgroups containing *S*"). Impredicativity makes such definitions land in `Prop` without climbing universes. It matches how classical mathematicians use power sets.

**2. Definitional proof irrelevance.**
Any two proofs `h₁ h₂ : P` of the same proposition are *definitionally* equal.
*Why:* In mathematics, *that* a proof exists matters, not *which* proof. Proof irrelevance makes subtypes behave like subsets: `⟨4, h₁⟩` and `⟨4, h₂⟩` are the same element of `{n // IsEven n}` regardless of which evenness proof was used. It also gives UIP for free.
*Cost:* Some constructive information is deliberately forgotten; and checking definitional equality becomes subtler in the kernel.

**3. Restricted elimination out of `Prop` ("subsingleton elimination").**
You cannot pattern-match on a proof of `P ∨ Q` to produce *data* (a `Bool` saying which side), only to produce another proof. Similarly you cannot extract the witness of `∃` as data.
*Why:* If proofs are all equal (point 2), then two different proofs of `P ∨ Q` (one `inl`, one `inr`) are equal — so a function from them to `Bool` would make `true = false`. Proof irrelevance *forces* this restriction. It is also what keeps impredicative `Prop` consistent and what allows proofs to be **erased** when compiling programs.

**4. Quotient types as a primitive.**
`Quot r` builds the quotient of a type by a relation, with the axiom `Quot.sound` (related elements become equal).
*Why:* Quotients are everywhere in mathematics (integers, rationals, modular arithmetic) and are awkward to simulate in plain type theory. Building them in also yields function extensionality as a theorem.

**5. Three axioms, and no more.**
Lean's kernel knows three axioms beyond its type theory:
- `propext : (a ↔ b) → a = b`
- `Quot.sound : r a b → Quot.mk r a = Quot.mk r b`
- `Classical.choice : Nonempty α → α`

From `Classical.choice` (with propext and funext), Lean *proves* the Law of Excluded Middle, `Classical.em`, following **Diaconescu's theorem** (1975): in a setting with extensionality, the axiom of choice implies excluded middle. You can always ask Lean which axioms a theorem depends on:

```lean
-- syntax: `#print axioms t` lists every axiom the proof of t depends on.
#print axioms Classical.em
-- 'Classical.em' depends on axioms: [propext, Classical.choice, Quot.sound]
```

> **⭐ Key point.** **Lean = intuitionistic CIC core + quotients + propext + Choice.** Strip away the three axioms and you have a constructive type theory where every proof is a program. Add them and you have a classical foundation roughly as strong as ZFC (in fact somewhat stronger, comparable to ZFC plus *n* inaccessible cardinals for every finite *n*, because each universe level acts like a further, larger universe of sets). Lean lets you see exactly which axioms each theorem uses.

**6. A programming language too.**
Lean 4 is implemented largely in Lean itself and compiles to efficient native code. Proofs (in `Prop`) are erased at compile time; only data computes. Definitions that use `Classical.choice` to produce data are marked `noncomputable` — they are valid mathematics but cannot be run.
*Why:* This lets the same system host verified programs (like this repository's hardware models), tactics written in Lean, and classical mathematics.

### Lean versus its siblings

| | Lean 4 | Rocq (Coq) | Agda | Isabelle/HOL |
|---|---|---|---|---|
| Foundation | CIC variant | CIC | Predicative MLTT (+ options) | Simple type theory (HOL) |
| Dependent types | Yes | Yes | Yes | No |
| Impredicative Prop | Yes | Yes | No (by default) | n/a |
| Definitional proof irrelevance | Yes | Optional (`SProp`) | Optional (`Prop`) | n/a |
| Default logic in practice | Classical (Mathlib) | Often constructive | Constructive | Classical |
| Univalence | No (incompatible with proof-irrelevant Prop + UIP) | No | Yes, in Cubical Agda | No |
| Main proof style | Tactics + terms | Tactics | Terms + pattern matching | Structured (Isar) + automation |

> **🔗 Bridge.** We now have both foundations fully in view: ZFC (Part II) and CIC/Lean (Part VI). Part VII puts them side by side and explains the reasons behind each design choice.

> **🧩 Running example.** Side by side: **ZFC** — ω is a von Neumann set, *E* = {*n* ∈ ω | ∃*m* ∈ ω, *n* = *m* + *m*} by Separation, the theorem is *E* ∪ *O* = ω, proved by induction on ω in classical first-order logic. **Lean** — `Nat` is an inductive type, `Even : Nat → Prop` is a predicate, the theorem is `∀ n, Even n ∨ Odd n`, proved by the recursor; with `⊕` and subtypes, the same proof *computes*. The next part compares these two pictures line by line.

---

# Part VII — Set Theory versus Type Theory

## Chapter 25. A side-by-side comparison

### The master table

| Aspect | Set theory (ZFC) | Type theory (MLTT / CIC / Lean) |
|---|---|---|
| Primitive notion | Set and membership ∈ | Type, term, and the typing judgment *a* : *A* |
| Layers | Logic (first-order, classical) *underneath*, axioms on top | Logic *built in* via Curry–Howard |
| Basic assertion | *a* ∈ *A* is a **proposition** (can be negated, combined) | *a* : *A* is a **judgment** (checked, not proved) |
| Can an object belong to many collections? | Yes: 2 ∈ ℕ, 2 ∈ ℝ, 2 ∈ {2, π} | No: each term has one type (up to ≡); `(2 : ℕ)` and `(2 : ℝ)` are different terms linked by a coercion |
| Functions | Sets of ordered pairs (graphs) — no computation | Primitive; given by λ-terms — compute by β-reduction |
| Proofs | Not mathematical objects of the theory; they live in the logic layer | Ordinary terms of the theory; first-class objects |
| Default logic | Classical | Intuitionistic core (classical by added axioms) |
| Existence | ∃ may be non-constructive | Σ always carries a witness; Lean's `∃` in `Prop` is irrelevant |
| Subcollections | {*x* ∈ *A* \| *P*(*x*)}: a set of elements of *A* | Subtype `{x : A // P x}`: pairs of an element and a proof |
| Equality | One global relation, extensional | Definitional ≡ vs propositional =; extensionality may need axioms |
| Encodings | Numbers, pairs, functions all encoded as sets | Numbers, pairs, functions are their own primitive or inductive types |
| Junk questions | "Is 1 ∈ 2?" — meaningful, answer depends on encoding | "Is 1 : 2?" — ill-formed; rejected by the type checker |
| Paradox prevention | Restricted comprehension (Separation); proper classes | Type stratification; universe hierarchy; positivity; termination |
| Quotients | Easy (equivalence classes are sets) | Need primitive support (`Quot`) or higher inductive types |
| Induction | A theorem about ω, proved from the axioms | Generated automatically for every inductive type |
| Computation | External: you compute *about* sets | Internal: terms reduce, and `#eval` runs them |
| Checking by machine | Possible (Metamath, Mizar, Isabelle/ZF), but proofs are long | Natural; type checking is proof checking |
| Strength | ZFC | Lean ≈ ZFC + *n* inaccessibles for each finite *n* |
| Typical user | Working mathematician (informally); set theorist | Proof assistant user; programming language theorist |

### Membership versus typing: the deep difference

In set theory, an object exists first and then may or may not belong to various sets. The number 2 is a particular set; it belongs to ℕ, to {2}, to {0, 1, 2}, and to infinitely many other sets. Membership is a relation *between already-existing objects*.

In type theory, an object comes into existence *already typed*. There is no "untyped 2" floating around that we later discover to be a natural number. A term is constructed as an element of a type, and its type is part of what it is. You cannot even *ask* whether a term has some other type, because "*a* : *B*" is not a proposition.

> **⭐ Key point.** Set theory is **global and extrinsic**: one universe of objects, and properties (including membership) are attached afterwards. Type theory is **local and intrinsic**: every object is born with its type, and the type determines what can be said about it. Almost every other difference in the table flows from this one.

Consequences you will feel in Lean:

- **Coercions.** In mathematics, ℕ ⊆ ℤ ⊆ ℚ ⊆ ℝ, so 2 is "the same" in each. In Lean, `(2 : ℕ)` and `(2 : ℝ)` are different terms, linked by a cast function `↑`. Lean inserts casts automatically, but proofs sometimes need to move them around (tactics `push_cast`, `norm_cast`).
- **No junk membership — but some junk values.** Type theory eliminates junk *questions*, but it introduces a different kind of junk: total functions must return *something* on every input. In Mathlib, `1 / 0 = 0` and the subtraction `2 - 5 = 0` on ℕ. These are conventions that make functions total, and theorems carry hypotheses like `b ≠ 0` where it matters.

### Interpretations between the two foundations

The two foundations are not isolated; each can model the other.

- **Types inside sets.** You can interpret type theory in ZFC (with enough inaccessible cardinals for the universes): each type becomes a set, each term an element, Π becomes a set of functions, `Prop` becomes the two-element set {false, true} (that is exactly the classical, proof-irrelevant reading Lean adopts). This "set-theoretic model" is how we know Lean is consistent relative to ZFC plus inaccessibles.
- **Sets inside types.** Peter Aczel (1978) showed how to build a model of (constructive) set theory *inside* Martin-Löf type theory, using a type of well-founded trees: each tree is a "set" whose elements are its subtrees. Mathlib contains a version of this (`ZFSet`), so you can do ZFC-style set theory inside Lean.

> **🔗 Bridge.** Because each foundation can interpret the other (given enough universes or inaccessibles), they agree on essentially all of ordinary mathematics. **Choosing between them is not about what is true; it is about what is convenient, natural, and machine-checkable.** That is the subject of the next chapter.

> **🧩 Running example.** Under the set-theoretic model of Lean, our `Even : Nat → Prop` becomes the set *E* (via its characteristic function into {false, true}), and `even_or_odd` becomes *E* ∪ *O* = ω. Under Aczel's model of sets inside type theory, ZFC's *E* becomes a well-founded tree built from `Nat`. The theorem survives both translations — which is why the choice of foundation does not change what is *true* about parity, only how we work with it.

### Sets inside Lean: `Set α`

Mathlib has a type `Set α` of subsets of a type `α`. It is defined as

```lean
-- syntax: `Type u` is the universe at level u, so Set works for types at every level.
def Set (α : Type u) := α → Prop
```

A "set" of elements of α is just a predicate on α, and `x ∈ s` is notation for `s x`. So in Lean, sets are always **sets of elements of some fixed type** — "typed sets". Union, intersection, complement are pointwise ∨, ∧, ¬. The correspondence between set operations and logic from Chapter 5 is now *definitional*.

> **⭐ Key point.** In Lean, the slogan "a set is a predicate" is literally the definition. Set theory's fundamental relation ∈ is implemented as function application. You get the familiar language of sets — but always within a type, so Russell's paradox cannot be formulated (there is no "type of all sets of all types").

---

## Chapter 26. Why the different choices were made

This chapter collects the reasons behind the design decisions we have met, organized by the question each decision answers.

### Why did mainstream mathematics adopt ZFC?

1. **Timing.** ZFC was settled by the 1920s–30s, when the urgent need was to restore confidence after the paradoxes. It did that with minimal disruption: mathematicians could keep working as before, with the reassurance that their constructions could *in principle* be encoded.
2. **Economy.** One primitive notion (∈), one kind of object. Easy to state, easy to study metamathematically (independence proofs, large cardinals).
3. **Classical logic.** It endorsed the reasoning mathematicians were already using.
4. **Flexibility.** Because everything is a set, any construction can be combined with any other without "type errors". Informal mathematics is very type-loose ("let *G* be a group and consider its underlying set…"), and ZFC accommodates this.
5. **Nobody had to use it directly.** Its role was a *reference standard* rather than a working language.

### Why did proof assistants adopt type theory?

1. **Built-in meaning check.** A machine needs to reject meaningless input. Type checking catches the vast majority of errors immediately (wrong arguments, misapplied lemmas) — the equivalent of a mathematician noticing "that doesn't even make sense".
2. **Proofs are data.** Under Curry–Howard, proofs are terms. The checker needs only one algorithm — type checking — to check both definitions and proofs. This makes the trusted core small.
3. **Computation is built in.** Definitional equality means the machine can verify `2 + 2 = 4`, or that a hardware model produces a particular output, by computing rather than by long deductions. Proofs by **reflection** (computing a decision procedure inside the logic) exploit this heavily.
4. **Structure for automation and humans.** Types tell tools what kind of thing each object is: a group, a real number, a function. Elaboration, type-class inference (finding the group structure on ℤ automatically), notation overloading, and automation all depend on this information. In raw ZFC, a machine would not know whether a given set is "meant" as a number, a pair, or a function.
5. **Programs and proofs in one language.** Verified software needs to state properties of programs; if programs and proofs are the same kind of thing, this is direct.
6. **Inductive definitions and their induction principles come for free**, and the most common objects in computer science (lists, trees, syntax, states) are inductive.

### Why intuitionistic core logic?

- Curry–Howard *naturally* yields intuitionistic logic (Chapter 17).
- A constructive core keeps computation meaningful: every closed term of type `Nat` reduces to a numeral.
- Classical principles can be added as axioms when needed (Chapter 16), but you cannot remove them once built in. Starting constructive keeps options open.

### Why then add classical axioms (in Lean)?

- **Mathlib's mission** is to formalize mainstream mathematics, which is classical. Rewriting it constructively would be enormous extra work, and sometimes impossible.
- **Proof irrelevance** already discards the computational content of proofs, so adding choice for propositions costs little.
- The **`noncomputable`** marker contains the damage: you can still compute with anything that does not depend on choice.

### Why intensional rather than extensional type theory?

- **Decidable type checking.** A checker must always terminate with "yes" or "no". Extensional type theory loses this.
- The cost — two equalities — is paid with tactics (`rw`, `simp`) and with axioms like funext/propext.

### Why universes?

- **Girard's paradox** makes `Type : Type` inconsistent. A hierarchy is the minimal fix. Universe polymorphism keeps it mostly invisible.

### Why a small kernel? (The de Bruijn criterion)

N. G. de Bruijn, designing Automath (1967), insisted that a proof checker's *correctness-critical* part be small enough to verify by hand, with everything else (parsing, automation, tactics) outside it, producing proof terms the kernel re-checks. This is the **de Bruijn criterion**. Robin Milner's **LCF** system (1972–79) achieved a similar guarantee differently: theorems are an abstract data type that can only be produced by the inference rules. Lean follows de Bruijn: tactics, however clever or buggy, only *produce* a proof term; the kernel *checks* it.

> **⭐ Key point.** **You do not have to trust the automation, only the kernel.** A tactic that searches cleverly but incorrectly simply produces a term that the kernel rejects. This separation is what makes it safe to build enormous libraries and powerful automation on top of a small foundation — and it is the concrete realization of "finding is hard, checking is easy".

### Summary of the trade-offs

```
          Set theory (ZFC)                 Type theory (CIC/Lean)
  ┌──────────────────────────────┐  ┌──────────────────────────────┐
  │ + minimal primitives          │  │ + meaning checked by types    │
  │ + classical, familiar         │  │ + proofs are programs/data    │
  │ + flexible, untyped           │  │ + built-in computation        │
  │ + great for metamathematics   │  │ + induction for free          │
  │ − junk theorems               │  │ − two equalities              │
  │ − no computation              │  │ − coercions, junk values      │
  │ − proofs are huge if formal   │  │ − quotients/extensionality    │
  │ − machine has no structure    │  │   need extra principles       │
  └──────────────────────────────┘  └──────────────────────────────┘
          Reference standard                Working language
```

> **🔗 Bridge.** With the "why" in hand, we can look at the "how": what actually happens when you use a theorem prover.

> **🧩 Running example.** The running example shows each design rationale concretely: types reject nonsense like `Even true`; the proof *is* a term the kernel checks; `rfl` decides `Even 4`'s witness equation by computation; induction for `Nat` came for free from its `inductive` declaration; and the constructive proof also gives a program (`half`). ZFC can prove the same theorem — but none of these conveniences are built into it.

---

# Part VIII — Theorem Proving

## Chapter 27. How a proof assistant works

### The pipeline

When you type a theorem and its proof into Lean, it passes through several stages:

```
  Your text (surface syntax, notation, tactics)
        │  parsing
        ▼
  Syntax tree
        │  elaboration: fill in implicit arguments, resolve notation,
        │  insert coercions, find type-class instances, run tactics
        ▼
  Fully explicit term in the core type theory (the "proof term")
        │  kernel type checking
        ▼
  Accepted (added to the environment) — or rejected with an error
```

- **Elaboration** is large and complicated: it guesses implicit arguments (unification), resolves overloaded notation like `+`, inserts coercions, searches for instances (e.g. "ℝ is a field"), and runs tactics. It is *not* trusted.
- The **kernel** is small. It checks the final term against the rules of the type theory (Part VI). It *is* trusted.

> **⭐ Key point.** Everything you type is translated into a term of dependent type theory, and the kernel checks that term's type. A theorem is accepted when its proof term has the theorem's statement as its type — Curry–Howard in action.

### Terms and tactics

There are two ways to write a proof.

**Term mode:** write the proof term directly, as a program.

```lean
-- syntax: names may contain ' (prime), as in and_comm'.
theorem and_comm' (p q : Prop) : p ∧ q → q ∧ p :=
  -- syntax: `h.1` and `h.2` take the first and second parts of h (here, of a proof of p ∧ q).
  fun h => ⟨h.2, h.1⟩
```

**Tactic mode:** after `by`, give *instructions* that build the term step by step, while Lean shows you the current goal.

```lean
theorem and_comm'' (p q : Prop) : p ∧ q → q ∧ p := by
  -- syntax: `intro h` assumes the left side of → and names it h (the tactic version of fun h =>).
  intro h            -- goal: q ∧ p, with h : p ∧ q in context
  -- syntax: `obtain ⟨hp, hq⟩ := h` takes h apart into its two pieces and names them.
  obtain ⟨hp, hq⟩ := h
  -- syntax: `constructor` builds the goal with its constructor, leaving one goal per input.
  constructor        -- split into two goals: q, and p
  · exact hq
  · exact hp
```

Both produce essentially the same term. Tactics are a way to construct proof terms backwards from the goal, which is often how humans think ("to prove this, it suffices to prove…").

### The goal view is a sequent

While in tactic mode, Lean displays something like:

```
p q : Prop
hp : p
hq : q
⊢ q ∧ p
```

Above the `⊢` is the **context** (variables and hypotheses — Γ); below is the **goal**. This is exactly a sequent Γ ⊢ *A* (Chapter 13) and a typing judgment "find a term of type *A* in context Γ" (Chapter 11).

### A dictionary of basic tactics

| Tactic | Logical rule | What it does to the term |
|---|---|---|
| `intro h` | →I, ∀I | builds `fun h => _` |
| `exact t` | (any) | supplies the term `t` directly |
| `apply f` | →E (backwards) | uses `f : A → B` to reduce goal `B` to goal `A` |
| `constructor` | ∧I, ↔I, etc. | applies the type's constructor |
| `left` / `right` | ∨I₁ / ∨I₂ | `Or.inl _` / `Or.inr _` |
| `cases h` / `obtain` / `rcases` | ∧E, ∨E, ∃E | pattern matching on `h` |
| `use w` | ∃I | supplies the witness `w` |
| `exfalso` | ⊥E | changes goal to `False` |
| `contradiction` | ⊥E | finds `h : P` and `h' : ¬P` in context |
| `by_contra h` | classical reductio | assumes `¬goal`, goal becomes `False` |
| `by_cases h : P` | excluded middle (or decidability) | splits into `P` and `¬P` cases |
| `induction n` | the recursor | applies `Nat.rec` (or the type's recursor) |
| `rfl` | Eq.refl | closes `a = a` up to definitional equality |
| `rw [h]` | Eq elimination (J) | rewrites using `h : a = b` |
| `simp` | many | rewrites with a database of simplification lemmas |
| `omega`, `linarith`, `ring`, `decide` | decision procedures | automate arithmetic and decidable goals |

> **🔗 Bridge.** Every row in this table is something from an earlier chapter. `intro` is the introduction rule for → and ∀ (which are the same: Π). `cases` is an elimination rule (pattern matching on an inductive type). `induction` is the recursor. `rfl` is definitional equality. `by_contra` is classical. **Using a theorem prover is applying natural deduction, with the λ-terms built for you.**

> **🧩 Running example.** Our full proof uses almost every row: `intro n` (∀I), `induction n` (the recursor), `exact Or.inl ⟨0, rfl⟩` (∨I₁, ∃I, and definitional equality), `cases ih` (∨E), `obtain ⟨m, hm⟩` (∃E), `Or.inr` (∨I₂), and `omega` (a decision procedure for the arithmetic side-goals like `k + 1 = m + m + 1`). Every tactic in the proof of the running example corresponds to a rule of Chapter 13.

### Automation and trust

Powerful tactics like `simp`, `omega`, `linarith`, `aesop`, or calls to external SAT/SMT solvers search for proofs. Some produce a full proof term; others produce a certificate that a checked procedure verifies. Either way, the kernel has the final word. This is why proof assistants can safely use external solvers (an idea explored in this repository's SAT material): the solver finds, a checker verifies.

### What can go wrong

- **The statement is wrong.** The kernel guarantees the *proof* proves the *statement*. It cannot guarantee that the statement says what you *meant*. Formalizing a specification correctly is a human responsibility and a real source of errors. Reading definitions carefully is part of the job.
- **Inconsistent axioms.** If you add `axiom oops : False`, you can prove anything. `#print axioms` shows what a theorem depends on.
- **Kernel bugs.** Rare, and mitigated by independent re-checkers (Lean has several external kernel checkers that re-verify exported proofs).

---

## Chapter 28. A guided tour of Lean 4

This chapter walks through small examples that connect every earlier part of the document. The aim is recognition: each line should remind you of a chapter.

### Definitions and computation (Parts III, VI)

```lean
def double (n : Nat) : Nat := n + n

#eval double 21            -- 42: definitions compute

theorem double_eq (n : Nat) : double n = 2 * n := by
  -- syntax: `unfold f` replaces f in the goal by its definition.
  unfold double            -- goal: n + n = 2 * n
  -- syntax: `omega` automatically proves goals of whole-number arithmetic (+, −, comparisons).
  omega                    -- decision procedure for linear arithmetic
```

### Propositional logic (Parts I, IV, V)

```lean
-- Distributivity: a type isomorphism (A × (B ⊕ C) ≅ A × B ⊕ A × C) in logical form
theorem my_and_or_distrib (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  constructor
  -- syntax: `rintro pattern` is intro plus taking apart. In ⟨hp, hq | hr⟩ the `|` means
  --   "the second part is an or: name it hq in one case and hr in the other".
  · rintro ⟨hp, hq | hr⟩
    -- syntax: bullets `·` can be nested; indentation shows which goal they belong to.
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hr⟩
  -- syntax: parentheses group the two alternatives of the whole pattern.
  · rintro (⟨hp, hq⟩ | ⟨hp, hr⟩)
    · exact ⟨hp, Or.inl hq⟩
    · exact ⟨hp, Or.inr hr⟩
```

### Classical versus intuitionistic (Chapters 14–16)

```lean
-- Intuitionistic: no axioms needed.
theorem contrapositive (p q : Prop) (h : p → q) : ¬q → ¬p :=
  fun hnq hp => hnq (h hp)

-- Classical: needs excluded middle.
theorem by_contrapositive (p q : Prop) (h : ¬q → ¬p) : p → q := by
  intro hp
  exact Classical.byContradiction (fun hnq => h hnq hp)  -- classical step: assume ¬q, reach False

#print axioms contrapositive    -- does not depend on any axioms
#print axioms by_contrapositive -- depends on Classical.choice (and propext, Quot.sound)
```

`#print axioms` makes the classical/intuitionistic boundary *visible*.

### Quantifiers (Chapters 4, 20)

```lean
-- ∀ is a dependent function; ∃ is a pair of witness and proof.
-- syntax: `∃ m : Nat, P m` (∃ typed \exists) is "there is a natural number m with P m".
example : ∀ n : Nat, ∃ m : Nat, m > n :=
  -- syntax: a proof of ∃ is written ⟨witness, proof about the witness⟩.
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

-- Negation pushes through: ¬∃ ↔ ∀¬ (valid intuitionistically)
-- syntax: the type of a bound variable can be left out when Lean can infer it: `∃ n, P n`.
example (P : Nat → Prop) : (¬ ∃ n, P n) ↔ ∀ n, ¬ P n :=
  ⟨fun h n hn => h ⟨n, hn⟩, fun h ⟨n, hn⟩ => h n hn⟩
```

### Induction (Chapters 4, 22)

```lean
-- (this example uses `ring`, so it assumes `import Mathlib`)
def sumTo : Nat → Nat
  | 0     => 0
  -- syntax: the pattern `n + 1` matches any number that is "one more than n" (i.e. succ n).
  | n + 1 => sumTo n + (n + 1)

-- Gauss's formula, stated without division: 2 · (0 + 1 + … + n) = n · (n + 1)
theorem sumTo_formula (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  -- syntax: a case body can continue on the following, further-indented lines.
  | succ k ih =>
    -- syntax: `simp only [f]` simplifies the goal using only the listed facts (here, f's equations).
    simp only [sumTo]       -- unfold one step of the recursion
    rw [Nat.mul_add, ih]    -- use the induction hypothesis
    -- syntax: `ring` proves equations that follow from the algebra rules of + and ×.
    ring                    -- finish by commutative-ring arithmetic (from Mathlib)
```

The proof follows the definition: a case for 0 and a case for `n + 1` using the result for `n`. Same recursor, used twice.

### Inductive types and predicates (Chapter 22)

```lean
inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

-- syntax: naming a function `Tree.size` puts it in the Tree namespace, which lets you
--   write `t.size` for any tree t (dot notation, as with `.map` on lists).
def Tree.size : Tree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size + 1

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  -- syntax: `cases t` splits into one goal per constructor of t. `t₁ <;> t₂` runs t₂ on
  --   every goal produced by t₁. `simp [f]` simplifies using f's equations plus standard facts.
  cases t <;> simp [Tree.size]
```

### Equality (Chapter 23)

```lean
example : 3 + 4 = 7 := rfl                  -- definitional: computes
example (a b : Nat) : a + b = b + a := Nat.add_comm a b   -- propositional: needs a lemma
-- syntax: `funext h` turns h : ∀ x, f x = g x into a proof of f = g.
example (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := funext h  -- function extensionality
```

### Sets (Chapters 5, 25)

```lean
-- syntax: `import Mathlib` loads the Mathlib library (must be the first line of a file).
import Mathlib

-- syntax: `open Set` lets you write names from the Set namespace without the `Set.` prefix.
open Set

-- A set is a predicate; ∈ is application; ∩ is ∧.
-- syntax: ∩ (\cap), ∪ (\cup), ⊆ (\sub) and ᶜ (\^c, complement) are the usual set symbols.
example (α : Type) (s t : Set α) : s ∩ t ⊆ s := by
  intro x hx          -- hx : x ∈ s ∩ t, which unfolds to x ∈ s ∧ x ∈ t
  exact hx.1

-- De Morgan for sets is De Morgan for logic, pointwise.
example (α : Type) (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ := by
  -- syntax: `ext x` proves two sets equal by showing they have the same elements x.
  ext x
  simp [not_or]
```

### Isomorphisms (Chapter 19)

```lean
import Mathlib

-- Currying as an explicit type isomorphism (Equiv), not just a logical equivalence.
-- syntax: `A ≃ B` (typed \equiv) is the type of isomorphisms between A and B.
-- syntax: `def … where` followed by `field := value` lines fills in a structure's fields.
def curryEquiv (A B C : Type) : (A × B → C) ≃ (A → B → C) where
  -- syntax: `toFun f a b := …` defines the field toFun as the function taking f, a, b.
  toFun f a b := f (a, b)
  -- syntax: `p.1` and `p.2` are the first and second components of the pair p.
  invFun g p := g p.1 p.2
  left_inv f := rfl
  right_inv g := rfl
```

Here the round trips hold by `rfl` — definitionally! (The `left_inv` case relies on the η-rule for pairs, which Lean's kernel supports.) This is the type-level shadow of *c*^(*a*×*b*) = (*c*^*b*)^*a*.

> **⭐ Key point.** Lean's notation `A ≃ B` is a *structured* object: the two functions *and* the proofs that they are inverse. Logical equivalence `P ↔ Q` has only the two functions. The difference is proof relevance (Chapter 19), visible in the syntax.

---

## Chapter 29. Mathlib and the practice of formalization

### What Mathlib is

**Mathlib** is Lean's community-built library of formalized mathematics: algebra, analysis, topology, number theory, category theory, probability, measure theory, combinatorics and more — well over a million lines, maintained by hundreds of contributors, with every proof checked by the kernel. Landmark projects built on it include the **Liquid Tensor Experiment** (2020–22), which verified a cutting-edge theorem of Peter Scholze at his request, and the formalization of the **Polynomial Freiman–Ruzsa conjecture** proof (2023) within weeks of its announcement.

### Design patterns you will meet

**1. Type classes for structure.** A group is not a set with operations, but a *type* together with an *instance* of the type class `Group`. Lean finds instances automatically, so writing `a * b` for `a b : G` uses `G`'s group multiplication without you mentioning it. The **algebraic hierarchy** (monoid → group → ring → field, …) is a large network of classes with inheritance.

**2. Bundled versus unbundled.** Should "a group" be a single object (type + operations + proofs bundled together) or a type with separate structure passed as arguments? Mathlib uses both, for different purposes. Morphisms like `G →* H` (monoid homomorphisms) and `R ≃+* S` (ring isomorphisms) are bundled structures carrying their proofs.

**3. Total functions with junk values.** Division by zero is 0; `Nat.sub` truncates; `Real.sqrt` of a negative is 0. This keeps functions total and statements simple; lemmas carry side conditions (`(hb : b ≠ 0)`) where needed.

**4. Classical by default.** Mathlib opens classical reasoning broadly, and decidability instances are often provided classically. Computation is not the goal; truth is.

**5. Coercions everywhere.** ℕ → ℤ → ℚ → ℝ → ℂ, subtypes to their base type, structures to their carriers. `norm_cast` and `push_cast` move casts around.

**6. Filters and limits.** Analysis in Mathlib uses *filters* to treat all kinds of limits (sequences, functions, "eventually", "almost everywhere") uniformly — an example of choosing an abstraction that suits formalization better than the textbook definitions.

**7. Naming conventions and search.** Lemma names describe statements (`mul_comm`, `add_le_add_left`, `Nat.succ_le_iff`). Tools like `exact?`, `apply?`, and `rw?` search the library for lemmas that close or advance your goal.

### The workflow of formalization

1. **State** the definitions and theorem precisely (often the hardest part — see "the statement is wrong", Chapter 27).
2. **Sketch** the proof as a series of `have` steps with `sorry` placeholders (Lean accepts `sorry` with a warning).
3. **Fill** each `sorry`, searching Mathlib, using automation, adding lemmas.
4. **Refactor** for generality and reuse; contribute back.

> **⭐ Key point.** Formalization is a craft with its own skills: choosing good definitions, finding the right level of generality, knowing the library, and steering automation. It rewards exactly the foundations in this document: knowing *why* `rfl` fails (Chapter 23), *why* you can't extract a witness from `∃` (Chapter 24), *why* a cast appeared (Chapter 25), and *why* induction has the shape it has (Chapter 22).

> **🔗 Bridge.** You now have the main line: from arithmetic to a working understanding of Lean. Part IX sketches the branches that grow from this trunk — each one deepens a relationship you have already met.

> **🧩 Running example.** In Mathlib, the running example is already there: `Even n` and `Odd n` are defined (as `∃ r, n = r + r` and `∃ m, n = 2 * m + 1`) for any semiring, and `Nat.even_or_odd n : Even n ∨ Odd n` is a library lemma. Mathlib also provides `Nat.even_add`, `Nat.even_mul`, and a `Decidable (Even n)` instance, so `decide` can settle `Even 10`. Learning a library is largely learning *which running examples have already been done for you*.

---

# Part IX — Branches

Each branch below is a field in its own right. The summaries explain what the field is, how it connects to the trunk, and why you might go there next.

## Chapter 30. Category theory

### What it is

Category theory, founded by Samuel Eilenberg and Saunders Mac Lane in 1945, studies mathematical structures *through the maps between them*. A **category** has:

- **objects** *A*, *B*, *C*, …;
- **morphisms** (arrows) *f* : *A* → *B*;
- **composition**: from *f* : *A* → *B* and *g* : *B* → *C*, an arrow *g* ∘ *f* : *A* → *C*;
- **identities** id_*A* : *A* → *A*;

such that composition is associative and identities do nothing. That's all.

Examples: Sets and functions. Groups and homomorphisms. Types and programs. Propositions and proofs (an arrow *P* → *Q* exists exactly when *P* implies *Q*). A preorder (objects = elements, one arrow *a* → *b* exactly when *a* ≤ *b*).

### Universal properties: defining things by how they are used

Instead of saying what an object *is* (as set theory does with encodings), category theory says how it *relates to everything else*. The **product** *A* × *B* is an object with projections to *A* and *B* such that, for any object *X* with maps to *A* and *B*, there is exactly one map *X* → *A* × *B* compatible with them.

This definition doesn't care whether the pair is Kuratowski's {{*a*}, {*a*, *b*}} or anything else: *any* object with this property will do, and any two such objects are **uniquely isomorphic**. It captures exactly the structure of "pair" and nothing accidental — the opposite of a junk-theorem encoding.

> **⭐ Key point.** Universal properties define objects **up to unique isomorphism**, which is precisely how mathematicians actually think of them. This is the categorical answer to set theory's encoding problem, and the conceptual ancestor of univalence (Chapter 31).

Compare: the λ-calculus encoded numbers by their behaviour (Chapter 10); type theory defined types by introduction/elimination rules (Chapter 21); category theory defines objects by universal properties. **These are three versions of the same idea: a thing is characterized by how it can be built and used.** In fact the elimination rule of an inductive type *is* a universal property (the type is an "initial algebra").

### Cartesian closed categories and Curry–Howard–Lambek

A category is **Cartesian closed** if it has a terminal object (like Unit/⊤), products (like × / ∧), and **exponentials** *B*^*A* (like *A* → *B*), with the defining isomorphism

  Hom(*X* × *A*, *B*) ≅ Hom(*X*, *B*^*A*)

— currying, again. Joachim Lambek showed in the 1970s that the simply typed λ-calculus and Cartesian closed categories are essentially the same thing. Add coproducts (sums, ∨) and an initial object (⊥) and you get models of intuitionistic propositional logic.

### Functors, natural transformations, adjunctions

- A **functor** maps one category to another, preserving composition. (In programming: `List` is a functor; `List.map` lifts *f* : *A* → *B* to `List A → List B`.)
- A **natural transformation** is a uniform way to go between two functors. (In programming: a polymorphic function like `reverse : List A → List A` that works the same way for every *A*.)
- An **adjunction** is a pair of functors in a precise "best approximation" relationship. Adjunctions are everywhere: the currying isomorphism above says "− × *A*" is left adjoint to "(−)^*A*". Lawvere showed that **the quantifiers ∃ and ∀ are adjoints** to substitution — logic itself arises from adjunctions.

### Topos theory

A **topos** is a category that behaves enough like the category of sets that you can do mathematics inside it. Every topos has an **internal logic**, and it is in general **intuitionistic**. The Kripke and Heyting-algebra models of Chapter 15 are special cases. Topos theory shows that intuitionistic logic is not a restriction imposed by philosophers but the *natural* logic of a vast range of mathematical universes; classical logic is the special case of "Boolean" toposes.

> **🔗 Bridge.** Category theory connects to almost everything in this document: it explains Curry–Howard (Lambek), isomorphism (universal properties), intuitionistic logic (toposes), the quantifiers (adjunctions), and it is the language of homotopy type theory. Mathlib contains a large category theory library, and functional programming languages (Haskell especially) borrow its vocabulary: functors, monads, natural transformations.

> **🧩 Running example.** Categorically, our theorem has a crisp form: the map ℕ ⊕ ℕ → ℕ sending inl *m* ↦ *m* + *m* and inr *m* ↦ *m* + *m* + 1 is an **isomorphism** in the category of sets/types. "Every number is even or odd" says it is surjective; "never both" plus injectivity of doubling says it is injective. And the recursor that proved it is the unique map out of ℕ as an *initial algebra* — the universal property of ℕ.

**Where to learn:** Bartosz Milewski, *Category Theory for Programmers*; Tom Leinster, *Basic Category Theory*; Emily Riehl, *Category Theory in Context*; Steve Awodey, *Category Theory* (logic-oriented).

---

## Chapter 31. Homotopy type theory and univalence

### Types as spaces

Recall the Hofmann–Streicher groupoid model (Chapter 23): proofs of equality can be genuinely different. Around 2005–2009, Steve Awodey and Michael Warren, and independently Vladimir Voevodsky, saw that the identity type behaves exactly like **paths in a topological space**, as studied in homotopy theory:

| Type theory | Homotopy theory |
|---|---|
| Type *A* | Space |
| Term *a* : *A* | Point |
| Proof *p* : *a* = *b* | Path from *a* to *b* |
| Proof of *p* = *q* (for *p q* : *a* = *b*) | Homotopy (continuous deformation) between paths |
| refl | Constant path |
| Symmetry of = | Reversing a path |
| Transitivity of = | Concatenating paths |
| Function | Continuous map |
| Dependent type | Fibration |

From this viewpoint, UIP says "every space is a set of disconnected points", which is a strong and unnatural restriction. Dropping it reveals that type theory can describe higher-dimensional structure.

### The univalence axiom

Voevodsky proposed the **univalence axiom**: for types *A* and *B* in a universe,

  (*A* = *B*) ≃ (*A* ≃ *B*)

"Equality of types is equivalent to equivalence (isomorphism) of types." In words: **isomorphic types are equal**, and in a way that remembers *which* isomorphism.

> **⭐ Key point.** Univalence turns the mathematician's informal habit — "isomorphic structures are the same" — into a formal law. Every property, every construction automatically transfers along any isomorphism, because isomorphic things are literally equal and equality can be substituted. The "transport" problem of Chapter 19 disappears.

Univalence is *incompatible* with UIP (and therefore with Lean's definitional proof irrelevance applied to type equality): Bool ≃ Bool has two different equivalences (identity and negation), so by univalence there are two different proofs of Bool = Bool. This is why Lean is not univalent, and why HoTT is done in other systems.

### Higher inductive types

HoTT also introduces **higher inductive types (HITs)**: inductive types with constructors for *paths* as well as points. The circle is generated by a point `base` and a path `loop : base = base`. HITs give a clean treatment of **quotients** (glue points together by adding paths), something plain type theory found awkward (Chapter 5, Chapter 24).

### Synthetic homotopy theory

Because types are spaces, theorems of algebraic topology can be proved *synthetically* in type theory: for instance, that the fundamental group of the circle is ℤ, as a statement about the loop type of `S¹`. These proofs are formal, machine-checkable, and often quite short.

### Cubical type theory

In "book HoTT", univalence is an axiom, so it does not compute — a proof using it can get "stuck". **Cubical type theory** (Cohen, Coquand, Huber, Mörtberg, 2015) gives a constructive interpretation in which univalence is a *theorem* that computes. **Cubical Agda** implements it.

> **🔗 Bridge.** HoTT is where *equality*, *isomorphism*, and *logic* fully merge. It also offers a third foundational picture beside sets and ordinary types: **"univalent foundations"**, in which mathematical objects are homotopy types and "sameness" is always "sameness up to the right notion of isomorphism". It is an active research area rather than a mainstream tool, but its ideas (e.g. h-levels: propositions as types with at most one element up to paths, sets as types whose equality types are propositions) clarify concepts in every proof assistant.

> **🧩 Running example.** In HoTT, propositions are types with at most one element up to paths ("mere propositions"). `Even n` (with ∃ as truncated Σ) is one. But `Even n ⊕ Odd n` would *not* automatically be one — unless the two sides are mutually exclusive, which our companion theorem guarantees! So in HoTT, "not both" is exactly what makes "even or odd" a proposition rather than a type with two separate elements. With univalence, the isomorphism ℕ ⊕ ℕ ≃ ℕ even becomes an *equality* ℕ ⊕ ℕ = ℕ.

**Where to learn:** *Homotopy Type Theory: Univalent Foundations of Mathematics* (the "HoTT Book", 2013, free); Egbert Rijke, *Introduction to Homotopy Type Theory*; the Agda library `agda-unimath`.

---

## Chapter 32. Computability and incompleteness

### What is computable?

In 1936, three equivalent definitions of "computable function" appeared: Church's λ-calculus, Turing's machines, and Gödel–Herbrand–Kleene's general recursive functions. Their equivalence supports the **Church–Turing thesis**: these capture exactly what can be computed by any mechanical procedure.

### The halting problem

Turing proved there is no program *H* that, given any program *p* and input *x*, correctly decides whether *p* halts on *x*. Proof (a diagonal argument once more): if *H* existed, build *D*(*p*) := "if *H*(*p*, *p*) says halt, loop forever; otherwise halt". Then *D*(*D*) halts iff it doesn't.

### Gödel's incompleteness theorems

**First theorem (1931):** any consistent, effectively axiomatized theory that includes basic arithmetic has a sentence *G* that it can neither prove nor refute. Gödel's construction encodes formulas and proofs as numbers and builds *G* to say, in effect, "*G* is not provable" — a diagonal sentence.

**Second theorem:** such a theory cannot prove its own consistency.

### The diagonal, collected

| Result | Self-reference | Conclusion |
|---|---|---|
| Cantor (1891) | set of *a* with *a* ∉ *f*(*a*) | no surjection *A* → 𝒫(*A*) |
| Russell (1902) | set of *x* with *x* ∉ *x* | naive comprehension is inconsistent |
| Gödel (1931) | sentence saying "I am unprovable" | incompleteness |
| Church/Turing (1936) | program run on its own code | undecidability of halting/provability |
| Kleene–Rosser (1935), Curry | λ-term applied to itself | untyped λ-logic inconsistent |
| Girard (1972) | Type : Type | universes must be stratified |
| Positivity | `Bad → False` inside `Bad` | strict positivity check |

> **⭐ Key point.** Lawvere's fixed-point theorem (1969) unifies these: in any Cartesian closed category, if there is a map *A* → (*A* → *B*) that is "onto" in a suitable sense, then every function *B* → *B* has a fixed point. Since "negation" (or "flip a bit", or "loop if halts") has no fixed point, no such map exists. **One theorem, every paradox.** This is perhaps the deepest single relationship in this whole document.

### What this means for theorem proving

- **Lean cannot prove its own consistency** (second incompleteness theorem). Our confidence in it rests on its set-theoretic model (Chapter 25) and on careful kernel design.
- **There will always be true statements Lean cannot prove** — but they are rare in ordinary practice.
- **Full automation is impossible**: there is no algorithm that proves every provable statement in reasonable time (or decides provability at all). Human guidance plus checkable automation is the only route — which is exactly how proof assistants work.
- **Termination checking must be conservative**: the kernel accepts a safe subset of terminating functions.

### Complexity and SAT

Within the decidable, *how fast* matters. **SAT** (is a Boolean formula satisfiable?) is decidable but NP-complete (Cook, 1971): no known algorithm is fast in the worst case, yet modern **CDCL** solvers handle huge industrial instances. Hardware model checking and many automation tactics reduce to SAT or SMT. This connects to the rest of this repository: model checkers *search* (and can return counterexamples); theorem provers *check* (and can prove properties for all sizes); good verification uses both.

**Where to learn:** Michael Sipser, *Introduction to the Theory of Computation*; Peter Smith, *An Introduction to Gödel's Theorems*; Raymond Smullyan's puzzle books for the diagonal intuition; Douglas Hofstadter, *Gödel, Escher, Bach* for the cultural tour.

---

## Chapter 33. Proof theory, model theory, and other proof assistants

### Proof theory

Proof theory studies proofs as mathematical objects (Gentzen's tradition, Chapter 13). Key topics:

- **Cut elimination and normalization** — the logical side of program evaluation.
- **Ordinal analysis** — Gentzen (1936) proved the consistency of arithmetic using induction up to the ordinal ε₀, measuring the "strength" of a theory by an ordinal.
- **Linear logic** (Girard, 1987) — a logic where assumptions are *resources* that must be used exactly once; under Curry–Howard it corresponds to programs managing memory or state (Rust's ownership types have linear-logic ancestry).
- **Realizability** (Kleene, 1945) — interpreting proofs as programs that "realize" statements; the semantic counterpart of program extraction.

### Model theory

Model theory studies the relationship between theories and their models (Chapter 12's ⊨ side). Results include the **compactness theorem**, **Löwenheim–Skolem** (a first-order theory with an infinite model has models of every infinite size — so first-order axioms cannot pin down ℕ or ℝ uniquely), and **non-standard models** of arithmetic, in which Gödel's sentence is false. Model theory explains *why* incompleteness happens: the axioms admit unintended models.

### Reverse mathematics

Which axioms are really needed for a given theorem? **Reverse mathematics** (Harvey Friedman, Stephen Simpson) calibrates theorems against a ladder of subsystems of arithmetic, showing, for example, that certain theorems are *equivalent* to weak forms of choice or comprehension. `#print axioms` in Lean is a tiny everyday version of this question.

### Other proof assistants, and their foundations

| System | Foundation | Strengths |
|---|---|---|
| **Lean 4** | CIC variant + classical axioms | Mathlib; fast; also a programming language; large community |
| **Rocq (Coq)** | CIC | Mature; verified software (CompCert compiler, Four Colour Theorem, Feit–Thompson theorem); program extraction |
| **Agda** | Predicative MLTT; Cubical variant | Dependently typed programming; HoTT; elegant pattern matching |
| **Isabelle/HOL** | Simple type theory (HOL) | Powerful automation (Sledgehammer); seL4 verified OS kernel; Archive of Formal Proofs |
| **HOL4, HOL Light** | HOL (LCF style) | Small trusted cores; Flyspeck proof of the Kepler conjecture (HOL Light + Isabelle) |
| **Mizar** | Tarski–Grothendieck set theory | Long-running mathematical library in a readable language |
| **Metamath** | Any (usually ZFC) | Tiny verifier; every step explicit |
| **ACL2** | First-order logic over Lisp | Industrial hardware/software verification |
| **F\*, Dafny, Liquid Haskell, Idris** | Refinement or dependent types | Verified programming |

> **⭐ Key point.** The foundations debate of Part VII is not academic: every proof assistant *embodies* a foundational choice, and that choice shapes what is easy and hard in it. HOL systems (simple types, classical) have the strongest automation; CIC systems (dependent types) have the most expressive statements; set-theoretic systems (Mizar, Metamath) stay closest to textbook mathematics.

> **🔗 Bridge.** All the branches feed back into the trunk. Category theory explains Curry–Howard. HoTT re-examines equality. Computability explains the limits of automation. Proof theory explains normalization. Model theory explains incompleteness and the gap between ⊢ and ⊨. Part X draws the whole picture.

> **🧩 Running example.** Our parity theorem is *decidable* (Chapter 32), so a computer can settle any instance; it is provable with only very weak induction (proof theory); it holds in every model of arithmetic, standard or not (model theory); and it is an isomorphism ℕ ⊕ ℕ ≅ ℕ (category theory). Its harder cousin, Goldbach's conjecture, sits on the other side of every one of these lines.

---

# Part X — Synthesis

## Chapter 34. The whole picture: how the layers pour into each other

This chapter gathers the "Bridge" threads into a single picture. It is meant to be re-read after each stage of your study; each time, more of it will feel like something you know rather than something you have been told.

### The layer-by-layer cascade

Each layer solves a problem left open by the one below it, and leaves a new problem for the one above.

| Layer | What it provides | What it leaves open | Which layer answers |
|---|---|---|---|
| 0. Arithmetic → algebra | Variables, substitution, functions, recursion | What exactly counts as a valid argument? | 1 |
| 1. Informal logic and proof | Connectives, quantifiers, proof techniques, induction | What are mathematical objects? And can proof itself be made precise? | 2 and 4 |
| 2. Set theory | A universe of objects built from ∅; a standard foundation (ZFC) | Paradoxes required ad-hoc restrictions; no computation; proofs are external and huge | 3, 6 |
| 3. λ-calculus and types | Computation as substitution; types prevent self-application; termination | How do types relate to logic? | 4, 5 |
| 4. Formal logic | Proof as a precise object (natural deduction, sequents); classical vs intuitionistic | Why do the rules of logic look like typing rules? | 5 |
| 5. Curry–Howard | Propositions = types, proofs = programs, normalization = evaluation | Only propositional logic so far; quantifiers need types that depend on values | 6 |
| 6. Dependent type theory | ∀ = Π, ∃ = Σ, inductive types, recursion = induction, universes, equality | How does it compare to the standard foundation? What choices make it practical? | 7 |
| 7. Set vs type theory | Understanding the trade-offs and the reasons for each design | How do you actually use it? | 8 |
| 8. Theorem proving | Kernels, tactics, Lean, Mathlib | Deeper questions: structure (categories), equality (HoTT), limits (computability) | Branches |

### Six threads that run through everything

#### Thread 1: Self-reference and the diagonal

```
Cantor's diagonal ─► Russell's paradox ─► ZFC Separation / Russell's types
        │                                         │
        ├─► Gödel incompleteness            Church's simple types (no x x)
        ├─► Turing halting problem          Girard's paradox ─► universe hierarchy
        └─► Y combinator / Ω                Positivity check, termination check
                         ╲                   ╱
                   Lawvere's fixed-point theorem (one theorem behind all)
```

*Lesson:* every foundation and every proof assistant is shaped by the need to **block unrestricted self-reference**, and the limits of formal systems (incompleteness, undecidability) are the *unblockable* remainder of the same phenomenon.

#### Thread 2: Construction and evidence

```
Brouwer: truth = construction ─► Heyting/Kolmogorov: BHK interpretation
        ─► intuitionistic logic (no LEM) ─► Curry–Howard: proofs are programs
        ─► Σ-types carry witnesses ─► type-theoretic choice is a theorem
        ─► program extraction; Lean's computable definitions
```

*Lesson:* intuitionistic logic is the logic of **evidence you can compute with**. Classical logic is recovered by adding principles (LEM, choice) that assert truth without evidence — useful for mathematics, opaque to computation (or computational only via control effects, Chapter 18).

#### Thread 3: Introduction, elimination, and "defined by use"

```
Gentzen's intro/elim rules + harmony ─► MLTT's four kinds of rules
Church numerals (data = behaviour) ─► recursors / eliminators of inductive types
Category theory: universal properties ─► objects defined up to unique isomorphism
```

*Lesson:* the modern way to define a mathematical notion is **by how it is built and how it is used**, not by an encoding. This is why type theory has no junk membership questions and why category theory feels encoding-free.

#### Thread 4: Recursion = induction = elimination

```
Recursive definitions (Ch. 2) ─┐
                               ├─► the recursor Nat.rec (Ch. 22) ─► Lean's `induction` tactic
Proof by induction (Ch. 4) ────┘        │
                                        └─► every inductive type gets its own induction principle
```

*Lesson:* defining and proving are **the same activity** at different motives.

#### Thread 5: Isomorphism and sameness

```
Bijections (Ch. 2) ─► cardinality (Ch. 6) ─► type isomorphisms & type arithmetic (Ch. 19)
     ─► Curry–Howard(–Lambek) as an isomorphism of systems
     ─► universal properties (Ch. 30) ─► Equiv in Mathlib, transport
     ─► Hofmann–Streicher (equality proofs can differ) ─► univalence: (A = B) ≃ (A ≃ B)
```

*Lesson:* the question "**when are two things the same?**" has at least four answers — definitional equality, propositional equality, isomorphism, logical equivalence — and much of the craft of formalization is moving between them. HoTT is the attempt to make them coincide.

#### Thread 6: Checking versus finding

```
Hilbert's dream: decide everything ─► Gödel, Church, Turing: impossible
     ─► but checking a given proof is mechanical ─► de Bruijn criterion, LCF
     ─► small kernel + untrusted elaborator/tactics/solvers
     ─► SAT/SMT automation inside proof assistants; certificates re-checked
```

*Lesson:* the architecture of every proof assistant is the practical consequence of the 1930s limit theorems: **search freely, check rigorously**.

### The grand correspondence table

This table lines up the same concept across every layer of the document. Reading across a row is the best way to feel how the layers "pour into" each other.

| Logic (informal) | Natural deduction | Set theory | Type theory | Programming | Category theory | Lean |
|---|---|---|---|---|---|---|
| *P* and *Q* | ∧I / ∧E | intersection; pairs | product *A* × *B* | struct, tuple | product | `And`, `×` |
| *P* or *Q* | ∨I / ∨E | union (disjoint) | sum *A* + *B* | tagged union | coproduct | `Or`, `⊕` |
| if *P* then *Q* | →I / →E | function set *B*^*A* | function *A* → *B* | function | exponential | `→`, `fun` |
| false | ⊥E | ∅ | Empty | no values | initial object | `False`, `Empty` |
| true | ⊤I | one-point set | Unit | `()` | terminal object | `True`, `Unit` |
| for all *x* | ∀I / ∀E | ∏ of a family | Π-type | dependent function | right adjoint | `∀`, `(x : A) → B x` |
| exists *x* | ∃I / ∃E | (union of a family) | Σ-type | value + evidence | left adjoint | `∃`, `Σ`, subtype |
| *a* equals *b* | = rules | same elements | identity type | — | path (HoTT) | `Eq`, `rfl`, `rw` |
| induction | ind. rule | ω's least-ness | recursor | recursion | initial algebra | `induction`, `.rec` |
| proof | derivation | (external) | term | program | morphism | proof term |
| simplify proof | normalization | — | β-reduction | evaluation | composition laws | `#reduce`, `rfl` |
| "same structure" | logical equivalence | bijection | equivalence ≃ | refactoring | isomorphism | `↔`, `≃` |

### The running example, end to end

Here is the single statement *every natural number is even or odd*, followed through every layer. Reading down the right-hand column is the whole document in miniature.

| Layer (chapters) | What the statement is | What the proof is | What the layer adds |
|---|---|---|---|
| Arithmetic (1–2) | an English sentence about numbers | "they alternate: even, odd, even, …" | variables: "*n*" stands for any number; isEven by recursion |
| Informal logic (3–4) | ∀*n*, Even(*n*) ∨ Odd(*n*) | induction: base 0 = 0 + 0; step flips the case | precise connectives and quantifiers; induction mirrors the recursion |
| Set theory (5–8) | *E* ∪ *O* = ℕ, *E* ∩ *O* = ∅ | induction on ω inside ZFC | everything is a set; *E* by Separation; parity as a quotient; doubling as a bijection |
| λ-calculus and types (9–11) | `isEven : Nat → Bool` | (no proof yet — just a program) | computation and termination; isEven := λ*n*. *n* not true |
| Formal logic (12–16) | a formula with a derivation | a natural-deduction tree with ∨I, ∃I, ∨E, ∃E and induction | proofs as objects; normalization at *n* = 4 computes "even, half 2"; no LEM needed |
| Curry–Howard (17–19) | a type | a program returning a tag and a half | the proof **is** the halving algorithm; ℕ ⊕ ℕ ≅ ℕ as a type isomorphism |
| Dependent types (20–24) | `∀ n : Nat, Even n ∨ Odd n` | `Nat.rec` with a proposition as motive | ∀ = Π, ∃ = Σ; `Prop` vs `Type` decides whether you can extract the half |
| Set vs type theory (25–26) | `Even : Nat → Prop` vs the set *E* | the same induction, in two foundations | membership as a proposition vs typing as a judgment |
| Lean (27–29) | `theorem even_or_odd` | `intro`, `induction`, `cases`, `obtain`, `omega` | the kernel checks it; `#print axioms` shows it is constructive |
| Branches (30–33) | ℕ ⊕ ℕ ≃ ℕ; a decidable property | the initial-algebra map out of ℕ | categorical, homotopical, computational and model-theoretic readings |

And the companion facts, which appear at the same places:

- **Never both:** ¬(Even *n* ∧ Odd *n*) — a negation, provable in every logic; *E* ∩ *O* = ∅; makes "even or odd" a mere proposition in HoTT.
- **Sum of evens is even** — Chapter 1's first proof; in Lean, `even_add_even` (Appendix A).
- **Doubling is a bijection onto the evens** — Chapters 2, 6 and 19; in Lean, `double` and `double_injective`.
- **Goldbach's conjecture** — the cautionary cousin: built from the same ingredients, still unproved.

### What you should be able to say at the end

If you can explain each of the following in a few sentences to a friend, you understand the journey:

1. Why a proof is a program, and why a type checker is a proof checker.
2. Why "proof by contradiction" means two different things, only one of which is classical.
3. Why excluded middle has no program, and what `call/cc` has to do with it.
4. Why ∀ is a function and ∃ is a pair.
5. Why recursion and induction are the same thing.
6. Why `rfl` proves `n + 0 = n` but not `0 + n = n`.
7. Why there is no set of all sets and no type of all types — and why that is the same reason.
8. Why ZFC treats membership as a proposition while type theory treats typing as a judgment, and what follows from that.
9. Why Lean has an intuitionistic core but classical mathematics on top, and how `#print axioms` shows the boundary.
10. Why you only have to trust the kernel.
11. Why isomorphic things are "the same" for mathematicians, how Lean handles that with `≃`, and what univalence would change.
12. Why no proof assistant can ever prove everything or find every proof — and why that does not make them less useful.

---

## Chapter 35. A study plan, a reading list, and a glossary

### A staged study plan

The time estimates assume 5–8 hours per week. Stages overlap; the Lean thread runs alongside everything.

| Stage | Duration | Topics (chapters) | Main resources | Lean in parallel |
|---|---|---|---|---|
| A | 1–3 months | Algebra fluency (2) | Khan Academy Pre-algebra and Algebra 1 | Natural Number Game, first worlds |
| B | 2–4 months | Logic and proof (3–4) | Hammack, *Book of Proof*; Velleman, *How to Prove It* | Finish Natural Number Game |
| C | 2–3 months | Sets, functions, relations, infinity (5–8) | Hammack; Halmos, *Naive Set Theory*; Enderton, *Elements of Set Theory* | *Mathematics in Lean*, sets & functions chapters |
| D | 2–3 months | Functional programming (9) | *Functional Programming in Lean* | write small programs and prove facts about them |
| E | 1–2 months | λ-calculus and simple types (10–11) | Rojas, *A Tutorial Introduction to the Lambda Calculus*; Pierce, *Types and Programming Languages* ch. 1–11 | — |
| F | 2–3 months | Formal logic; classical vs intuitionistic (12–16) | van Dalen, *Logic and Structure*; SEP entries on intuitionistic logic | *Theorem Proving in Lean 4*, ch. 1–4; `#print axioms` experiments |
| G | 1–2 months | Curry–Howard, isomorphisms (17–19) | Wadler, *Propositions as Types*; Sørensen & Urzyczyn, *Lectures on the Curry–Howard Isomorphism* | write the same proof in term and tactic mode |
| H | 2–4 months | Dependent type theory (20–24) | *Theorem Proving in Lean 4* (rest); Nederpelt & Geuvers, *Type Theory and Formal Proof*; HoTT Book ch. 1 | define inductive types and predicates |
| I | ongoing | Theorem proving practice (27–29) | *Mathematics in Lean*; Mathlib docs; Lean Zulip | formalize a proof from *Book of Proof* |
| J | as desired | Branches (30–33) | Milewski; Leinster; HoTT Book; Sipser; Peter Smith | Mathlib's category theory; Cubical Agda |

### How to study

- **Do exercises.** Reading about proofs does not teach proving. Aim for twice as much time on exercises as on reading.
- **Let Lean be your tutor.** It never accepts a gap. When it rejects something, understanding *why* is often the lesson.
- **Revisit the Bridges.** After each stage, reread the "🔗 Bridge" boxes of this document and Chapter 34. You will understand more each time.
- **Expect to be stuck.** A day on one idea is normal. Switch to a parallel thread (Lean, a different book) and come back.
- **Ask.** The Lean Zulip `#new members` stream is welcoming to beginners.

### Reading list by topic

**Gentle starts**
- Richard Hammack, *Book of Proof* (free online)
- Daniel Velleman, *How to Prove It*
- Kevin Buzzard et al., *Natural Number Game* (online)
- Philip Wadler, "Propositions as Types" (essay and talk)

**Set theory**
- Paul Halmos, *Naive Set Theory*
- Herbert Enderton, *Elements of Set Theory*
- Yiannis Moschovakis, *Notes on Set Theory*
- Kenneth Kunen, *Set Theory* (advanced: independence, forcing)

**Logic**
- Dirk van Dalen, *Logic and Structure*
- Jean-Yves Girard, Yves Lafont, Paul Taylor, *Proofs and Types* (free online)
- Anne Troelstra and Helmut Schwichtenberg, *Basic Proof Theory* (advanced)
- Stanford Encyclopedia of Philosophy: "Intuitionistic Logic", "Natural Deduction Systems in Logic", "The Development of Proof Theory"

**Types and programming languages**
- David Thrane Christiansen, *Functional Programming in Lean* (free)
- Benjamin Pierce, *Types and Programming Languages*
- Robert Harper, *Practical Foundations for Programming Languages*
- Morten Heine Sørensen and Paweł Urzyczyn, *Lectures on the Curry–Howard Isomorphism*

**Dependent type theory and Lean**
- Jeremy Avigad, Leonardo de Moura, Soonho Kong, Sebastian Ullrich, *Theorem Proving in Lean 4* (free)
- Jeremy Avigad, Patrick Massot, *Mathematics in Lean* (free)
- Rob Nederpelt and Herman Geuvers, *Type Theory and Formal Proof*
- Per Martin-Löf, *Intuitionistic Type Theory* (the 1984 "Bibliopolis" notes)
- Benjamin Pierce et al., *Software Foundations* (Rocq, free)

**Branches**
- Bartosz Milewski, *Category Theory for Programmers* (free)
- Tom Leinster, *Basic Category Theory* (free)
- *Homotopy Type Theory: Univalent Foundations of Mathematics* (free)
- Egbert Rijke, *Introduction to Homotopy Type Theory*
- Michael Sipser, *Introduction to the Theory of Computation*
- Peter Smith, *An Introduction to Gödel's Theorems*

### Glossary

**α-equivalence** — Two λ-terms that differ only in the names of bound variables are the same.

**Axiom** — A statement accepted without proof as a starting point.

**Axiom of Choice (AC)** — From any family of non-empty sets one can choose an element of each. Independent of ZF; in Lean, `Classical.choice`.

**β-reduction** — The computation rule of the λ-calculus: (λ*x*. *t*) *u* ⟶ *t*[*x* := *u*]. Corresponds to removing a detour in a proof.

**BHK interpretation** — Brouwer–Heyting–Kolmogorov: the meaning of each connective given by what counts as a proof of it.

**Bijection** — A function that is one-to-one and onto; a perfect pairing.

**Calculus of Inductive Constructions (CIC)** — The dependent type theory behind Rocq and (a variant) Lean.

**Cardinality** — The size of a set, defined via bijections.

**Cartesian closed category** — A category with products and function objects; the categorical model of simply typed λ-calculus.

**Classical logic** — Logic including the Law of Excluded Middle.

**Constructor** — A way of building elements of an inductive type; an introduction rule.

**Context (Γ)** — The list of assumptions (typed variables and hypotheses) in force.

**Curry–Howard correspondence** — Propositions are types; proofs are programs; proof simplification is computation.

**Currying** — Turning a function of two arguments into a function returning a function: (*A* × *B* → *C*) ≅ (*A* → *B* → *C*).

**Cut elimination** — Gentzen's theorem that lemmas (cuts) can be eliminated from sequent-calculus proofs.

**de Bruijn criterion** — A proof checker's trusted core should be small enough to verify by hand.

**Decidable proposition** — One for which an algorithm can determine truth; for it, *P* ∨ ¬*P* is constructively provable.

**Definitional equality (≡)** — Equality the type checker sees by computation; a judgment.

**Dependent type** — A type that depends on a value, e.g. `Vector Nat n`.

**Diagonal argument** — Cantor's technique of constructing an object that differs from each item in a list; the root of most paradoxes and limit theorems.

**Elaboration** — The untrusted process that turns surface syntax and tactics into explicit kernel terms.

**Elimination rule** — How to use a proof/element of a type; recursors, projections, application.

**Equivalence (≃)** — In Lean, a type isomorphism: two functions and proofs they are mutually inverse.

**Ex falso quodlibet** — From falsehood, anything follows (⊥ → *P*).

**Extensionality** — Objects are equal if they behave the same (sets with the same elements; functions with the same outputs).

**Function extensionality (funext)** — (∀*x*, *f x* = *g x*) → *f* = *g*. A theorem in Lean via quotients.

**Girard's paradox** — `Type : Type` is inconsistent; the reason for the universe hierarchy.

**Heyting algebra** — Algebraic model of intuitionistic logic (e.g. open sets of a space).

**Higher inductive type** — An inductive type with path constructors (HoTT).

**Homotopy type theory (HoTT)** — Type theory interpreted with types as spaces and equality as paths.

**Identity type** — The type *a* = *b* of proofs of equality; generated by `refl`.

**Impredicativity** — Defining something by quantifying over a collection that includes it; allowed for Lean's `Prop`.

**Inductive type** — A type freely generated by its constructors, with an automatically generated recursor.

**Intensional type theory** — Type theory where definitional and propositional equality differ; type checking is decidable.

**Introduction rule** — How to prove/build an element of a type; constructors, λ, pairing.

**Intuitionistic logic** — Logic without the Law of Excluded Middle; the logic of construction and computation.

**Isomorphism** — A structure-preserving bijection; a way two things are "the same up to renaming".

**Judgment** — A basic assertion of type theory, such as "*a* : *A*" or "*a* ≡ *b*", checked rather than proved.

**Kernel** — The small trusted core of a proof assistant that checks proof terms.

**Kripke model** — A semantics of intuitionistic logic as growing states of knowledge.

**λ-calculus** — Church's minimal language of functions: variables, abstraction, application.

**Law of Excluded Middle (LEM)** — *P* ∨ ¬*P*.

**Mathlib** — Lean's community library of formalized mathematics.

**Modus ponens** — From *P* → *Q* and *P*, conclude *Q*; corresponds to function application.

**Motive** — In a recursor, the type family describing what is being constructed for each input; decides whether you are recursing or proving by induction.

**Natural deduction** — Gentzen's proof system based on introduction and elimination rules with temporary assumptions.

**Normal form** — A term (or proof) that cannot be reduced further.

**Π-type** — The type of dependent functions; the type-theoretic ∀.

**Positivity** — A restriction on inductive definitions that prevents paradoxical self-reference.

**Predicate** — A proposition with a parameter; a function into `Prop`.

**Proof irrelevance** — Any two proofs of the same proposition are equal; definitional in Lean's `Prop`.

**Proper class** — A collection too large to be a set (e.g. all sets) in ZFC.

**Propositional equality (=)** — Equality as a proposition that may need a proof.

**Propositional extensionality (propext)** — (*P* ↔ *Q*) → *P* = *Q*; an axiom in Lean.

**Quotient** — The type/set obtained by identifying equivalent elements.

**Recursor** — The eliminator of an inductive type; does both recursion and induction.

**Russell's paradox** — The set of all sets not members of themselves is contradictory.

**Sequent** — An expression Γ ⊢ Δ (or Γ ⊢ *A*) relating assumptions to conclusions; what Lean's goal view displays.

**Σ-type** — The type of dependent pairs; the type-theoretic ∃.

**Soundness / completeness** — Provable ⇒ true / true ⇒ provable.

**Strong normalization** — Every reduction sequence terminates; for typed λ-calculi it implies logical consistency.

**Subtype** — `{x : A // P x}`: elements of *A* paired with proofs of *P*.

**Tactic** — A command that builds part of a proof term interactively.

**Type** — A classification of terms; under Curry–Howard, also a proposition.

**Type class** — A mechanism for attaching structure (like "is a group") to types, found automatically by Lean.

**Univalence** — The axiom (*A* = *B*) ≃ (*A* ≃ *B*): equality of types is isomorphism.

**Universe** — A type whose elements are types; arranged in a hierarchy to avoid paradox.

**ZFC** — Zermelo–Fraenkel set theory with Choice; the standard set-theoretic foundation.

---

### A last word

You started with addition and subtraction. The path in this document ends at a place where a computer checks, with complete certainty, reasoning about infinite structures — and where the reasoning, the objects reasoned about, and the programs that compute are all made of one material. Every step along the way was taken by someone trying to answer a simple question honestly: *what are we really doing when we say "therefore"?* You now have a map of their answers. The rest is walking it.

---

# Appendix A — The running example in Lean

This file collects the running example's Lean code in one place. It uses only core Lean 4 (no Mathlib), so it can be pasted into the Lean web editor or saved as a `.lean` file in a Lean project. The comments point back to the chapters where each piece is explained.

```lean
/-
  The running example of "From Counting to Proof":
  every natural number is even or odd.
  Core Lean 4 only (no Mathlib needed).
-/
-- syntax: `/- … -/` (above) is a comment that can span several lines.
-- syntax: `namespace RunningExample` prefixes every following name with RunningExample.
--   (so our Even does not clash with others); `end RunningExample` at the bottom closes it.
namespace RunningExample

-- Chapter 1: the definitions.
-- syntax: `abbrev` is like `def`, but Lean unfolds it eagerly, so ⟨witness, proof⟩ works directly.
abbrev Even (n : Nat) : Prop := ∃ m, n = m + m
abbrev Odd  (n : Nat) : Prop := ∃ m, n = m + m + 1

-- Chapter 4 / 13: proving an existential means giving a witness.
example : Even 4 := ⟨2, rfl⟩
example : Odd 7  := ⟨3, rfl⟩

-- Chapter 1: the sum of two even numbers is even.
theorem even_add_even {a b : Nat} (ha : Even a) (hb : Even b) : Even (a + b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨k, hk⟩ := hb
  -- syntax: `by tac` can appear inside a term to prove just one piece with a tactic.
  exact ⟨m + k, by omega⟩

-- Chapter 3: no number is both (a proof of a negation: intuitionistic).
theorem not_even_and_odd (n : Nat) : ¬ (Even n ∧ Odd n) := by
  -- syntax: patterns nest: ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ takes apart a pair of two ∃-proofs.
  rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
  omega

-- Chapter 2 / 9: the program that computes parity, by recursion.
def isEven : Nat → Bool
  | 0     => true
  -- syntax: `!b` is boolean "not": !true = false and !false = true.
  | n + 1 => !isEven n

#eval isEven 7    -- false

-- Chapters 4 / 22: the main theorem, by induction (same shape as isEven).
theorem even_or_odd : ∀ n : Nat, Even n ∨ Odd n := by
  intro n
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ k ih =>
    -- syntax: `cases h with | inl x => … | inr y => …` splits on how the "or" h was built,
    --   naming the proof inside each case.
    cases ih with
    | inl he =>
      obtain ⟨m, hm⟩ := he
      exact Or.inr ⟨m, by omega⟩
    | inr ho =>
      obtain ⟨m, hm⟩ := ho
      exact Or.inl ⟨m + 1, by omega⟩

-- Chapters 17 / 20: the same proof, written with Σ/subtypes instead of ∃/∨.
-- Now it is data: it computes which case holds AND the half.
-- syntax: `A ⊕ B` (typed \oplus) is a sum type: an element is `.inl a` or `.inr b`.
def halve : (n : Nat) → {m // n = m + m} ⊕ {m // n = m + m + 1}
  | 0     => .inl ⟨0, rfl⟩
  | n + 1 =>
    -- syntax: `match e with | pattern => …` is pattern matching on a value inside a body.
    match halve n with
    | .inl ⟨m, h⟩ => .inr ⟨m, by omega⟩
    | .inr ⟨m, h⟩ => .inl ⟨m + 1, by omega⟩

def half (n : Nat) : Nat :=
  match halve n with
  | .inl ⟨m, _⟩ => m
  | .inr ⟨m, _⟩ => m

#eval half 7          -- 3
-- syntax: `.isLeft` asks whether a sum-type value is an `.inl` (true) or an `.inr` (false).
#eval (halve 7).isLeft -- false: 7 is odd

-- Chapter 22: the inductive-predicate version.
inductive IsEven : Nat → Prop where
  | zero : IsEven 0
  | add_two : IsEven n → IsEven (n + 2)

example : IsEven 4 := .add_two (.add_two .zero)

-- Induction on the proof of IsEven n, written as a recursive function.
theorem IsEven.toEven : IsEven n → Even n
  | .zero      => ⟨0, rfl⟩
  | .add_two h =>
    -- syntax: `let ⟨m, hm⟩ := e` takes e apart and names its pieces for the lines below.
    let ⟨m, hm⟩ := h.toEven     -- the "induction hypothesis" is a recursive call
    ⟨m + 1, by omega⟩

-- Chapter 23: definitional vs propositional equality.
example : Even 4 := ⟨2, rfl⟩                     -- 4 ≡ 2 + 2 by computation
example (n : Nat) : Even (n + n) := ⟨n, rfl⟩     -- definitional: same expression
example (n : Nat) : Even (2 * n) := ⟨n, by omega⟩ -- 2 * n = n + n needs a proof

-- Chapter 5 / 25: sets as predicates (core-Lean version of Mathlib's Set).
abbrev Evens : Nat → Prop := Even
abbrev Odds  : Nat → Prop := Odd

-- every number is in Evens ∪ Odds, and nothing is in Evens ∩ Odds
example (n : Nat) : Evens n ∨ Odds n := even_or_odd n
example (n : Nat) : ¬ (Evens n ∧ Odds n) := not_even_and_odd n

-- Chapter 6 / 19: doubling pairs ℕ with the evens one-to-one.
-- syntax: ⟨n + n, n, rfl⟩ flattens nested brackets: it means ⟨n + n, ⟨n, rfl⟩⟩.
def double (n : Nat) : {e // Even e} := ⟨n + n, n, rfl⟩

theorem double_injective {a b : Nat} (h : (double a).val = (double b).val) : a = b := by
  -- syntax: `simp … at h` simplifies the hypothesis h instead of the goal.
  simp [double] at h
  omega

-- Chapter 16 / 24: which axioms did we use?
#print axioms even_or_odd
#print axioms not_even_and_odd

end RunningExample
```

Things to try once it compiles:

1. Hover over `even_or_odd` and `halve` and compare their types: one is a proposition about all `n`, the other a function returning data. They are the same proof, in `Prop` and in `Type` (Chapters 17, 20 and 24).
2. Change `#eval half 7` to other numbers. Then try to write `half` using `even_or_odd` instead of `halve`; Lean will refuse to let you pattern-match on a proof in `Prop` to produce a `Nat` (Chapter 24, subsingleton elimination).
3. Read the output of `#print axioms even_or_odd`. `Classical.choice` should not appear (Chapter 16).
4. Replace the `induction` proof with `by_cases h : Even n` and see what Lean asks for (Chapter 14): you will still need the real argument for the "not even" case.
5. Delete the `| 0 => true` line of `isEven` and read the error: a missing case is a missing base case of the induction (Chapter 22).
