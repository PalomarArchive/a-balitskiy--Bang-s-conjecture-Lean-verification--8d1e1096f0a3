module

public import Mathlib

/-!
# Bang's affine plank conjecture

Theorem 1 of the integration proof, stated directly in terms of real
coordinate space and affine maps. This module imports no project code.
-/

set_option autoImplicit false

public section

/-- A finite family of closed planks covering a convex body has total
relative width at least one. Each functional is nonconstant. A plank may
have zero width. Its denominator is the range of the same functional on K. -/
theorem Bang.affinePlank :
  ∀ (d n : ℕ) (K : Set (Fin d → ℝ)),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ (f : Fin n → ((Fin d → ℝ) →ᵃ[ℝ] ℝ)) (l u : Fin n → ℝ),
      (∀ i, ∃ x y, f i x ≠ f i y) →
      (∀ i, l i ≤ u i) →
      (∀ x ∈ K, ∃ i, l i ≤ f i x ∧ f i x ≤ u i) →
      1 ≤ ∑ i, (u i - l i) / (sSup (f i '' K) - sInf (f i '' K)) := by
  sorry
