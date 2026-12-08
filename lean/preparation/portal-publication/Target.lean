import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.Pairwise
import Mathlib.Topology.Algebra.Polynomial

open scoped BigOperators Polynomial

/-- The coefficient of degree `r` counts the independent sets of size `r`. -/
noncomputable def oboudiIndependencePolynomial {n : ℕ}
    (G : SimpleGraph (Fin n)) : Polynomial ℝ := by
  classical
  exact ∑ r ∈ Finset.range (n + 1),
    Polynomial.C ((G.indepSetFinset r).card : ℝ) * Polynomial.X ^ r

/-- Oboudi's weak order, evaluated on the interval from the first graph's greatest root. -/
def oboudiGraphGe {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ ξ : ℝ,
    IsGreatest {x : ℝ | (oboudiIndependencePolynomial G).eval x = 0} ξ ∧
      ∀ x ∈ Set.Icc ξ 0,
        (oboudiIndependencePolynomial G).eval x ≤
          (oboudiIndependencePolynomial H).eval x

/-- Strict comparison on independence-equivalence classes. -/
def oboudiGraphGt {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  oboudiGraphGe G H ∧
    oboudiIndependencePolynomial G ≠ oboudiIndependencePolynomial H

/-- A decreasing chain of trees represented by labelled graphs on `Fin n`. -/
def oboudiTreeChain {n : ℕ} (trees : List (SimpleGraph (Fin n))) : Prop :=
  trees ≠ [] ∧ (∀ G ∈ trees, G.IsTree) ∧ trees.Pairwise oboudiGraphGt

/-- Oboudi's Conjecture 2, arXiv:1303.3222v1, p. 9. Moving the 2 to the left
expresses the bound without truncated subtraction at small orders. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (trees : List (SimpleGraph (Fin n))),
    oboudiTreeChain trees → trees.length + 2 ≤ n
