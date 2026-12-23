# Basic of Iris:
Most part of this guid is from [proof_mode](https://gitlab.mpi-sws.org/iris/iris/-/blob/master/docs/proof_mode.md), [Iris from the ground up](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), [Iris tutorial](https://github.com/logsem/iris-tutorial), [Iris Note](https://iris-project.org/tutorial-material.html) and the expriences.

Some points about Iris:
- As there are a lot of tactics that are commen between Iris and Rocq, the iris named these common i + name of tactic(with first capital char). For example `intro` in rocq will become `iIntro`
- ## Intros Pattern
    The introduction patterns are used to destruct the a hypothesis. Two important tactics that are commen to destruct are `iIntros` and `iDestruct`. There are different way of introduction of connectives. 
    ### 1. `iIntros`
    - ∀ a b : iProp Σ, a ∗ b -∗ b.  `iIntros (a b) "[HA HB]".`
    - ∀ a b : iProp Σ, a ∨ b -∗ b.  `iIntros (a b) "[HA | HB]".`
    - ∀ x : prodO locO locO, Reach' Φ x -∗ Reach Ψ x. `iIntros ([x_n x_m]) "HReach"`
    ### 2. `iDestruct`
    This one useually use to destruct the hypothesis in context.
    - ∀ a b : iProp Σ, (a ∨ b) ∗ b -∗ b.  `intros (a b) HAB. destruct HAB as [[HA | HB] HB2]. `
    - ∀ a b : iProp Σ, (b ∧ b) -∗ b. `iIntros (a b) "HAB". iDestruct "HAB" as "[HB _]".`

- ## Basic Tactics
- ## Compare and Set (CAS)
- ## Resource Algebra(RA)
- CMRAs 
- ## Invarients
    - ### concept
    - ### opening
    - ### closeing
