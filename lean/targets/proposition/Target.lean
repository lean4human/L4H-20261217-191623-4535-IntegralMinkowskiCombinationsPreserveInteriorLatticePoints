import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas

open Set
open scoped BigOperators

private abbrev WhiddenQuestion11Space (d : ℕ) := Fin d → ℝ

private def whiddenQuestion11Lattice {d : ℕ} (v : Fin d → ℤ) : WhiddenQuestion11Space d :=
  fun i => (v i : ℝ)

private def whiddenQuestion11IntegralPolytope {d : ℕ} (P : Set (WhiddenQuestion11Space d)) : Prop :=
  ∃ V : Set (Fin d → ℤ), V.Finite ∧ V.Nonempty ∧ P = convexHull ℝ (whiddenQuestion11Lattice '' V)

private def whiddenQuestion11InteriorLattice {d : ℕ} (P : Set (WhiddenQuestion11Space d)) : Prop :=
  ∃ v : Fin d → ℤ, whiddenQuestion11Lattice v ∈ interior P

private def whiddenQuestion11MinkowskiCombination {s d : ℕ} (w : Fin s → ℝ)
    (P : Fin s → Set (WhiddenQuestion11Space d)) : Set (WhiddenQuestion11Space d) :=
  {p | ∃ x : Fin s → WhiddenQuestion11Space d, (∀ i, x i ∈ P i) ∧ ∑ i, w i • x i = p}

/-- The universal assertion in Whidden, arXiv:2612.21284v1, Question 1.1. -/
def wishpool_target_prop : Prop :=
  ∀ (d s : ℕ), 0 < s → ∀ (w : Fin s → ℝ) (P : Fin s → Set (WhiddenQuestion11Space d)),
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (∑ i, w i = 1) →
    (∀ i, whiddenQuestion11IntegralPolytope (P i) ∧ whiddenQuestion11InteriorLattice (P i)) →
    whiddenQuestion11IntegralPolytope (whiddenQuestion11MinkowskiCombination w P) →
    whiddenQuestion11InteriorLattice (whiddenQuestion11MinkowskiCombination w P)

