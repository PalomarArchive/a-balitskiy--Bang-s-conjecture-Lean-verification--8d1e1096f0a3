module

public import Solution

/-!
# Independent check of the public theorem

This file imports the finished proof. Its only inputs are the hypotheses
of Theorem 1, with coverage now written as inclusion in an indexed union.
The conclusion is written using the order and division on real numbers.
-/

set_option autoImplicit false

public theorem checkPlankCover
    {d n : ℕ} {K : Set (Fin d → ℝ)}
    (compact : IsCompact K) (convex : Convex ℝ K)
    (inside : (interior K).Nonempty)
    (f : Fin n → ((Fin d → ℝ) →ᵃ[ℝ] ℝ)) (l u : Fin n → ℝ)
    (nonconstant : ∀ i, ∃ x y, f i x ≠ f i y)
    (endpoints : ∀ i, l i ≤ u i)
    (cover : K ⊆ ⋃ i : Fin n, {x | f i x ∈ Set.Icc (l i) (u i)}) :
    1 ≤ ∑ i, (u i - l i) / (sSup (f i '' K) - sInf (f i '' K)) := by
  refine Bang.affinePlank d n K compact convex inside f l u nonconstant endpoints ?_
  intro x hx
  exact Set.mem_iUnion.mp (cover hx)

#print axioms Bang.mass_linear
#print axioms Bang.proposition3
#print axioms Bang.line_nonneg
#print axioms Bang.axis_sum
#print axioms Bang.Lines.estimate
#print axioms Bang.Lines.right_array
#print axioms Bang.quantitative
#print axioms Bang.affinePlank
#print axioms checkPlankCover
