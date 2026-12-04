# QROM Security Report

## 1. Executive summary

## 2. Introduction

This report is about the actual security of leanSPHINCS against quantum adversaries. The question we want to answer is practical: how should the parameters of leanSPHINCS be set so that signatures made today remain secure in the long term, against quantum computers that do not exist yet but may exist within the lifetime of the deployment?

We approach the question from two sides.

* **Reductions.** A security proof bounds the forging probability of any adversary within a given model in terms of its resources: the number of hash evaluations, how many of them run in parallel, the number of signatures it obtains. Such a bound is a guarantee, but only within its model (the quantum random-oracle model or the random-permutation model, §3.1) and only as tight as the proof. A loose proof forces parameters larger than necessary.

* **Best-known attacks.** The concrete attacks (Grover search on a hash target, search for a covering FORS instance, and so on) give the other side: an upper bound on the security, and a check on how much the reductions lose. Where a reduction and an attack meet, the bound is tight and the parameters are set by the attack. Where they do not, the gap is the price of the proof, and we have to decide whether to pay it in parameters or to accept a proof-free margin.

Both sides depend on how one counts. A quantum adversary's cost is not a single number: hash evaluations, sequential depth, and the number of parallel processors each cost differently, and the wall-clock time of a sequential computation is set by the clock speed of the quantum computer (§7). The model section fixes these conventions and what "bits of security" means in this setting. The later sections apply them to the leanSPHINCS variants in question, state what the reductions prove and the attacks achieve, and end with the concrete numbers.

## 3. Model

### 3.1 QROM vs. RPM

### 3.2 Cost model

### 3.3 Bit security in the quantum setting

## 4. SPHINCS variants

## 5. Security via reductions

## 6. Security via best-known attacks

## 7. Speed of quantum computers

## 8. Concrete numbers
