module

public import BangByIntegration

/-!
# The affine plank theorem

The proof below uses the integration argument in BangByIntegration.Proof.
The statement is the same as in Challenge, which is compiled separately.
-/

set_option autoImplicit false

public section

/-- Theorem 1. The sum of relative widths of a finite plank cover is at least one. -/
theorem Bang.affinePlank :
  ∀ (d n : ℕ) (K : Set (Fin d → ℝ)),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ (f : Fin n → ((Fin d → ℝ) →ᵃ[ℝ] ℝ)) (l u : Fin n → ℝ),
      (∀ i, ∃ x y, f i x ≠ f i y) →
      (∀ i, l i ≤ u i) →
      (∀ x ∈ K, ∃ i, l i ≤ f i x ∧ f i x ≤ u i) →
      1 ≤ ∑ i, (u i - l i) / (sSup (f i '' K) - sInf (f i '' K)) :=
  Bang.theorem1
