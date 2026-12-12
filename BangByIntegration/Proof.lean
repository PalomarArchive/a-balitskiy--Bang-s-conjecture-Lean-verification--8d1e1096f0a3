module

public import Mathlib

/-!
# Bang's affine plank conjecture by integration

The project formalizes the integration proof of the affine plank inequality.
The independent statement and its proved counterpart are in Challenge and
Solution. Section 23 below proves the theorem and the quantitative bound (6.3)
for arbitrary positive-width planks, with the covering assumption used only
after that bound has been established.

We use the support function of the entire compact body and right derivatives
on the facets of the integration boxes. The symbols none, some false and
some true encode the letters 0, − and +. The independent factors for zero
letters in (H3) have been integrated out.
-/

set_option autoImplicit false

@[expose] public section

/-! ## 1. The affine theorem -/

section

namespace Bang

/-- Theorem 1 of *Bang's affine plank conjecture by integration*.
For a convex body in real coordinate space, every finite cover by closed
planks has total relative width at least one. Each defining affine map is
nonconstant. The endpoints of an individual plank may coincide. -/
def AffinePlankTheorem : Prop :=
  ∀ (d n : ℕ) (K : Set (Fin d → ℝ)),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ (f : Fin n → ((Fin d → ℝ) →ᵃ[ℝ] ℝ)) (l u : Fin n → ℝ),
      (∀ i, ∃ x y, f i x ≠ f i y) →
      (∀ i, l i ≤ u i) →
      (∀ x ∈ K, ∃ i, l i ≤ f i x ∧ f i x ≤ u i) →
      1 ≤ ∑ i, (u i - l i) / (sSup (f i '' K) - sInf (f i '' K))

end Bang

end

/-! ## 2. Linear version -/

section

namespace Bang

/-- Bang's affine plank conjecture for a convex body in real coordinate space.
An affine functional's constant term can be subtracted from both endpoints,
so it suffices to use linear functionals. The planks are closed and may have
zero width. The denominator is the oscillation of the functional on `K`. -/
def AffinePlankConjecture : Prop :=
  ∀ (d n : ℕ) (K : Set (Fin d → ℝ)),
    IsCompact K →
    Convex ℝ K →
    (interior K).Nonempty →
    ∀ (f : Fin n → ((Fin d → ℝ) →L[ℝ] ℝ)) (l u : Fin n → ℝ),
      (∀ i, f i ≠ 0) →
      (∀ i, l i ≤ u i) →
      (∀ x ∈ K, ∃ i, l i ≤ f i x ∧ f i x ≤ u i) →
      1 ≤ ∑ i, (u i - l i) / (sSup (f i '' K) - sInf (f i '' K))

end Bang

end

/-! ## 3. Absorbing the affine constants -/

section

namespace Bang

/-- Absorb the constant term into the endpoints. Translation of both extrema
by that term preserves the oscillation on a nonempty compact body. -/
theorem of_linear (h : Bang.AffinePlankConjecture) : AffinePlankTheorem := by
  intro d n K hK hconv hint f l u hf hlu hcover
  let c (i : Fin n) := f i 0
  let g (i : Fin n) := (f i).linear.toContinuousLinearMap
  have rep (i : Fin n) (x : Fin d → ℝ) : f i x = g i x + c i := by
    simpa only [vadd_eq_add, add_zero, g, c, LinearMap.coe_toContinuousLinearMap'] using
      (f i).map_vadd 0 x
  have hg (i : Fin n) : g i ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := hf i
    intro hzero
    apply hxy
    rw [rep i x, rep i y, hzero]
    rfl
  have width (i : Fin n) : sSup (f i '' K) - sInf (f i '' K) =
      sSup (g i '' K) - sInf (g i '' K) := by
    let e := OrderIso.addRight (c i)
    have him : f i '' K = e '' (g i '' K) := by
      rw [Set.image_image]
      exact congrArg (fun a : (Fin d → ℝ) → ℝ => a '' K) (funext (rep i))
    have hc := hK.image (g i).continuous
    have hn := (hint.mono interior_subset).image (g i)
    rw [him, ← e.map_csSup' hn hc.bddAbove, ← e.map_csInf' hn hc.bddBelow]
    exact add_sub_add_right_eq_sub _ _ _
  have cov (x) (hx : x ∈ K) : ∃ i, l i - c i ≤ g i x ∧ g i x ≤ u i - c i := by
    obtain ⟨i, hi, hj⟩ := hcover x hx
    rw [rep] at hi hj
    exact ⟨i, sub_le_iff_le_add.mpr hi, le_sub_iff_add_le.mpr hj⟩
  have bound := h d n K hK hconv hint g (fun i => l i - c i) (fun i => u i - c i)
    hg (fun i => sub_le_sub_right (hlu i) _) cov
  simpa only [width, sub_sub_sub_cancel_right] using bound

/-- Conversely, every nonzero linear functional is a nonconstant affine
functional. This verifies that the two formulations have the same scope. -/
theorem affine_iff_linear : AffinePlankTheorem ↔ Bang.AffinePlankConjecture := by
  refine ⟨?_, of_linear⟩
  intro h d n K hK hconv hint f l u hf hlu hcover
  refine h d n K hK hconv hint (fun i => (f i).toLinearMap.toAffineMap) l u ?_ hlu hcover
  intro i
  change ∃ x y, f i x ≠ f i y
  by_contra! he
  apply hf i
  ext x
  exact (he x 0).trans (map_zero (f i))

end Bang

end

/-! ## 4. Partial and complete words -/

section

/-! The finite inequality for weights on partial binary words. -/

namespace Bang.Basic

/-- A missing coordinate is marked by `none`. -/
abbrev X (n : ℕ) := Fin n → Option Bool

variable {n : ℕ}

/-- The empty word. -/
def root : X n := fun _ => none

/-- Regard a complete binary word as a partial word. -/
def full (ω : Fin n → Bool) : X n := fun i => some (ω i)

/-- Delete the letter in coordinate `i`. -/
def parent (F : X n) (i : Fin n) : X n := Function.update F i none

/-- Put the letter `s` in coordinate `i`. -/
def child (F : X n) (i : Fin n) (s : Bool) : X n := Function.update F i (some s)

/-- The diagonal coefficient is the signed facet integral.
The second sum runs over ordered pairs of distinct present coordinates. -/
def LocalBound (w : X n → ℝ) (b : X n → Fin n → ℝ) : Prop :=
  ∀ (F : X n) (u : Fin n → ℝ),
    (∑ i, if F i ≠ none then b F i * (u i)^2 else 0) +
    (∑ i, ∑ j, if F i ≠ none ∧ F j ≠ none ∧ i ≠ j then
      w (parent (parent F i) j) * u i * u j else 0)
      ≤ (∑ i, if F i ≠ none then w (parent F i) * u i else 0)^2 / w F

/-- The two extensions at a missing coordinate satisfy a stronger bound at the root. -/
def SumBound (p : Fin n → ℝ) (w : X n → ℝ) (b : X n → Fin n → ℝ) : Prop :=
  ∀ (E : X n) (i : Fin n), E i = none →
    (if E = root then (p i)⁻¹ else 0) ≤ w E + ∑ s, b (child E i s) i

end Bang.Basic

end

/-! ## 5. Midpoint log-concavity -/

section

noncomputable section
namespace Bang.Basic

abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Midpoint log-concavity of a positive function. -/
def MPL {n : ℕ} (f : Vec n → ℝ) : Prop :=
  ∀ x y, Real.sqrt (f x * f y) ≤ f ((2:ℝ)⁻¹ • (x+y))

variable {n : ℕ} {Z : Type}

/-- Each letter selects one coefficient in each row. -/
def lin (Y : Fin n → Bool → Z → ℝ) (ω : Fin n → Bool) (z : Z) (x : Vec n) :=
  ∑ i, x i * Y i (ω i) z

end Bang.Basic
end

end

/-! ## 6. Integrating over a box -/

section

/-! Iterated integration over a finite set of coordinates. The upper endpoint
is T, while the lower endpoints are the components of x. -/

noncomputable section
namespace Bang.Basic
open MeasureTheory Function

variable {n : ℕ}

def cutList (T : ℝ) (f : Vec n → ℝ) : List (Fin n) → Vec n → ℝ
  | [] => f
  | i :: l => fun x => ∫ t in x i..T, cutList T f l (update x i t)

/-- Integrate from the variable lower endpoints x to T in the coordinates of S. -/
def cut (T : ℝ) (S : Finset (Fin n)) (f : Vec n → ℝ) (x : Vec n) : ℝ :=
  cutList T f S.toList x

@[simp] theorem cut_empty (T : ℝ) (f : Vec n → ℝ) (x : Vec n) :
    cut T ∅ f x = f x := by simp [cut, cutList]

lemma cutList_continuous (T : ℝ) (l : List (Fin n)) {f : Vec n → ℝ}
    (hf : Continuous f) : Continuous (cutList T f l) := by
  induction l with
  | nil => simpa only [cutList] using hf
  | cons i l ih =>
    rw [cutList]
    have h : Continuous (uncurry fun (x : Vec n) (t : ℝ) => cutList T f l (update x i t)) :=
      ih.comp (continuous_update i)
    have hu := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := T) h (continuous_apply i)
    convert hu.neg using 1
    funext x
    exact intervalIntegral.integral_symm _ _

theorem cut_continuous (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ} (hf : Continuous f) :
    Continuous (cut T S f) :=
  cutList_continuous T S.toList hf

private lemma cutList_perm (T : ℝ) {f : Vec n → ℝ} (hf : Continuous f)
    {l l' : List (Fin n)} (h : l.Perm l') : cutList T f l = cutList T f l' := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [cutList, ih]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | swap i j l =>
    by_cases hij : i = j
    · subst j
      rfl
    have hij : i ≠ j := hij
    funext x
    simp only [cutList, update_of_ne hij, update_of_ne hij.symm, update_comm hij]
    let F (a b : ℝ) := cutList T f l (update (update x j a) i b)
    have hc : Continuous F.uncurry := by
      have hh := cutList_continuous T l hf
      have hconst : Continuous (fun _ : ℝ × ℝ => x) := continuous_const
      exact hh.comp ((hconst.update j continuous_fst).update i continuous_snd)
    apply intervalIntegral_intervalIntegral_swap (F := F)
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

theorem cut_insert (T : ℝ) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    {f : Vec n → ℝ} (hf : Continuous f) (x : Vec n) :
    cut T (insert i S) f x = ∫ t in x i..T, cut T S f (update x i t) := by
  unfold cut
  rw [cutList_perm T hf (Finset.toList_insert hi), cutList]

private lemma cut_slice_continuous (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ}
    (hf : Continuous f) (x : Vec n) (i : Fin n) :
    Continuous (fun t : ℝ => cut T S f (update x i t)) := by
  have h : Continuous (fun _ : ℝ => x) := continuous_const
  exact (cut_continuous T S hf).comp (h.update i continuous_id)

theorem cut_pos (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ} (hf : Continuous f)
    (hpos : ∀ y, 0 < f y) (x : Vec n) (hx : ∀ i ∈ S, x i < T) :
    0 < cut T S f x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simpa using hpos x
  | @insert i S hi ih =>
    rw [cut_insert T hi hf]
    have hxi := hx i (Finset.mem_insert_self _ _)
    have hpos' (t : ℝ) : 0 < cut T S f (update x i t) := by
      refine ih (update x i t) ?_
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [update_of_ne hji]
      exact hx j (Finset.mem_insert_of_mem hj)
    exact intervalIntegral.integral_pos hxi
      (cut_slice_continuous T S hf x i).continuousOn (fun t _ => (hpos' t).le)
      ⟨x i, Set.left_mem_Icc.mpr hxi.le, hpos' _⟩

theorem cut_add (T : ℝ) (S : Finset (Fin n)) {f g : Vec n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : Vec n) :
    cut T S (fun y => f y + g y) x = cut T S f x + cut T S g x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i S hi ih =>
    rw [cut_insert T hi (f := fun y => f y + g y) (hf.add hg), cut_insert T hi hf, cut_insert T hi hg]
    simp_rw [ih]
    exact intervalIntegral.integral_add
      ((cut_slice_continuous T S hf x i).intervalIntegrable _ _)
      ((cut_slice_continuous T S hg x i).intervalIntegrable _ _)

theorem cut_sub (T : ℝ) (S : Finset (Fin n)) {f g : Vec n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : Vec n) :
    cut T S (fun y => f y - g y) x = cut T S f x - cut T S g x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i S hi ih =>
    rw [cut_insert T hi (f := fun y => f y - g y) (hf.sub hg), cut_insert T hi hf, cut_insert T hi hg]
    simp_rw [ih]
    exact intervalIntegral.integral_sub
      ((cut_slice_continuous T S hf x i).intervalIntegrable _ _)
      ((cut_slice_continuous T S hg x i).intervalIntegrable _ _)

theorem cut_smul (T : ℝ) (S : Finset (Fin n)) (r : ℝ) (f : Vec n → ℝ) (x : Vec n) :
    cut T S (fun y => r * f y) x = r * cut T S f x := by
  unfold cut
  induction S.toList generalizing x with
  | nil => simp [cutList]
  | cons i l ih =>
    simp only [cutList, ih]
    exact intervalIntegral.integral_const_mul _ _

theorem cut_congr (T : ℝ) (S : Finset (Fin n)) {f g : Vec n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : Vec n)
    (h : ∀ y : Vec n, (∀ i ∈ S, y i ∈ Set.uIcc (x i) T) →
      (∀ i ∉ S, y i = x i) → f y = g y) : cut T S f x = cut T S g x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simpa using h x (by simp) (by simp)
  | @insert i S hi ih =>
    rw [cut_insert T hi hf, cut_insert T hi hg]
    apply intervalIntegral.integral_congr
    intro t ht
    refine ih (update x i t) ?_
    intro y hy hz
    apply h y
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        rwa [hz i hi, update_self]
      · have hji : j ≠ i := by rintro rfl; contradiction
        simpa only [update_of_ne hji] using hy j hj
    · intro j hj
      rw [Finset.mem_insert, not_or] at hj
      rw [hz j hj.2, update_of_ne hj.1]

theorem cut_mono (T : ℝ) (S : Finset (Fin n)) {f g : Vec n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : Vec n) (hx : ∀ i ∈ S, x i ≤ T)
    (h : ∀ y : Vec n, (∀ i ∈ S, y i ∈ Set.Icc (x i) T) →
      (∀ i ∉ S, y i = x i) → f y ≤ g y) : cut T S f x ≤ cut T S g x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simpa using h x (by simp) (by simp)
  | @insert i S hi ih =>
    rw [cut_insert T hi hf, cut_insert T hi hg]
    refine intervalIntegral.integral_mono_on (hx i (Finset.mem_insert_self _ _))
      ((cut_slice_continuous T S hf x i).intervalIntegrable _ _)
      ((cut_slice_continuous T S hg x i).intervalIntegrable _ _) ?_
    intro t ht
    refine ih (update x i t) ?_ ?_
    · intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [update_of_ne hji]
      exact hx j (Finset.mem_insert_of_mem hj)
    intro y hy hz
    apply h y
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        rwa [hz i hi, update_self]
      · have hji : j ≠ i := by rintro rfl; contradiction
        simpa only [update_of_ne hji] using hy j hj
    · intro j hj
      rw [Finset.mem_insert, not_or] at hj
      rw [hz j hj.2, update_of_ne hj.1]

end Bang.Basic
end

end

/-! ## 7. Analytic definitions -/

section

noncomputable section
namespace Bang
open Bang.Basic Finset
variable {n : ℕ} {Z : Type}

/-- The support function of one choice of signs. -/
def H (Y : Fin n → Bool → Z → ℝ) (ω : Fin n → Bool) (x : Vec n) : ℝ :=
  ⨆ z, lin Y ω z x

def dens (Y : Fin n → Bool → Z → ℝ) (ω : Fin n → Bool) (x : Vec n) : ℝ :=
  Real.exp (-H Y ω x)

/-- The negative derivative of the mass on a translated facet. -/
def B (T : ℝ) (S : Finset (Fin n)) (f : Vec n → ℝ) (i : Fin n) : ℝ :=
  -derivWithin (fun r : ℝ => cut T (S.erase i) f (r • Pi.single i 1)) (Set.Ici 0) 0

/-- Every translated facet has a right derivative at the origin. -/
def slopeOK (T : ℝ) (S : Finset (Fin n)) (f : Vec n → ℝ) : Prop :=
  ∀ i ∈ S, HasDerivWithinAt (fun r : ℝ => cut T (S.erase i) f (r • Pi.single i 1))
    (-B T S f i) (Set.Ici 0) 0

/-- The numerical assertion for a compact family of signed affine tests. -/
def CompactTests : Prop :=
  ∀ (n : ℕ) (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (p : Fin n → ℝ) (Y : Fin n → Bool → Z → ℝ),
    (0 < n) → (∀ i, 0 < p i) → (∀ i s, Continuous (Y i s)) →
    (∀ i z, Y i false z + Y i true z = -1) →
    (∀ i, (⨆ z, Y i false z) + (⨆ z, Y i true z) = (p i)⁻¹ - 1) →
    (∀ ω : Fin n → Bool, ∃ q : Vec n, (∀ i, 0 ≤ q i) ∧ (∃ i, 0 < q i) ∧
      ∀ z, lin Y ω z q ≤ 0) → 1 ≤ ∑ i, p i

end Bang
end

end

/-! ## 8. The geometric reduction -/

section

/-!
The geometric part of Theorem 1. Work on the original compact body, with
the two functions for each plank normalized by the plank width. Weakly
separate each signed image from the open positive orthant (Proposition 2).
Enlarging the planks and taking a limit handles any zero widths.
-/

namespace Bang
open Bang.Basic

/-- A nonzero linear functional has positive oscillation on a body. -/
theorem osc_positive {d : ℕ} {K : Set (Fin d → ℝ)}
    (hc : IsCompact K) (hi : (interior K).Nonempty)
    (f : (Fin d → ℝ) →L[ℝ] ℝ) (hf : f ≠ 0) :
    0 < sSup (f '' K) - sInf (f '' K) := by
  obtain ⟨x, hx⟩ := hi
  have hs : Function.Surjective f := by
    apply LinearMap.surjective (f := f.toLinearMap)
    intro h
    apply hf
    ext y
    exact DFunLike.congr_fun h y
  have ho : IsOpen (f '' interior K) := f.isOpenMap hs _ isOpen_interior
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
    (ho.mem_nhds (Set.mem_image_of_mem f hx))
  have hy : f x + ε / 2 ∈ f '' K := by
    apply Set.image_mono interior_subset
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have hfc := hc.image f.continuous
  have hu := le_csSup hfc.bddAbove hy
  have hl := csInf_le hfc.bddBelow (Set.mem_image_of_mem f (interior_subset hx))
  linarith

/-- Proposition 2, separation. The signed image does not meet the open
orthant. A separating functional has a fixed sign on each coordinate. -/
private theorem separate_orthant {n : ℕ} {S : Set (Vec n)}
    (hconv : Convex ℝ S) (hne : S.Nonempty) (hmiss : ∀ y ∈ S, ∃ i, y i ≤ 0) :
    ∃ q : Vec n, (∀ i, 0 ≤ q i) ∧ (∃ i, 0 < q i) ∧
      ∀ y ∈ S, ∑ i, q i * y i ≤ 0 := by
  have hint (x : Vec n) : x ∈ interior (Set.Ici (0 : Vec n)) ↔ ∀ i, 0 < x i := by
    rw [← Set.pi_univ_Ici, interior_pi_set (Set.finite_univ)]
    simp [Set.mem_pi]
  have hd : Disjoint (interior (Set.Ici (0 : Vec n))) S := by
    rw [Set.disjoint_left]
    intro x hx hxS
    obtain ⟨i, hi⟩ := hmiss x hxS
    exact (hi.not_gt ((hint x).mp hx i))
  have ho : (interior (Set.Ici (0 : Vec n))).Nonempty :=
    ⟨fun _ => 1, (hint _).mpr (fun _ => zero_lt_one)⟩
  obtain ⟨f, a, hf, ha, hb⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_Ici 0) hconv hd ho hne
  have ha0 : 0 ≤ a := by simpa using ha 0 Set.self_mem_Ici
  let e : Fin n → Vec n := fun i => Pi.single i 1
  let q : Vec n := fun i => -f (e i)
  have hq (i : Fin n) : 0 ≤ q i := by
    apply neg_nonneg.mpr
    by_contra! hi
    have he : (0 : Vec n) ≤ e i := Pi.single_nonneg.mpr zero_le_one
    have h := ha (((a + 1) / f (e i)) • e i)
      (smul_nonneg (div_nonneg (by linarith) hi.le) he)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi.ne'] at h
    linarith
  have hform (y : Vec n) : ∑ i, q i * y i = -f y := by
    have hdecomp : ∑ i, y i • e i = y := by
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, e, Pi.single_apply]
    conv_rhs => rw [← hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, q, mul_neg, Finset.sum_neg_distrib, mul_comm]
  refine ⟨q, hq, ?_, fun y hy => (hform y).trans_le (neg_nonpos.mpr (ha0.trans (hb y hy)))⟩
  by_contra! hn
  have hz (i : Fin n) : q i = 0 := le_antisymm (hn i) (hq i)
  apply hf
  ext y
  simpa [hz] using (hform y).symm

/-- The reduction in §§2 and 4 for positive widths. The compact index space
is the body itself. Every support function is therefore the original one. -/
theorem plank_positive (h : CompactTests) {d n : ℕ} {K : Set (Vec d)}
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (f : Fin n → (Vec d →L[ℝ] ℝ)) (l u : Fin n → ℝ)
    (hf : ∀ i, f i ≠ 0) (hlu : ∀ i, l i < u i)
    (hcover : ∀ x ∈ K, ∃ i, l i ≤ f i x ∧ f i x ≤ u i) :
    1 ≤ ∑ i, (u i - l i) / (sSup (f i '' K) - sInf (f i '' K)) := by
  have hne : K.Nonempty := hi.mono interior_subset
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : Nonempty K := hne.to_subtype
  obtain ⟨x₀, hx₀⟩ := hi.mono interior_subset
  obtain ⟨i₀, _⟩ := hcover x₀ hx₀
  let w (i : Fin n) := u i - l i
  have hw (i : Fin n) : 0 < w i := sub_pos.mpr (hlu i)
  let Y (i : Fin n) (s : Bool) (x : Vec d) : ℝ :=
    if s then (f i x - u i) / w i else (l i - f i x) / w i
  refine h n K _ (fun i s (z : K) => Y i s z) (Nat.zero_le i₀.val |>.trans_lt i₀.isLt)
    (fun i => div_pos (hw i) (osc_positive hc hi (f i) (hf i))) ?_ ?_ ?_ ?_
  · intro i s
    cases s <;> simp only [Y, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  · intro i z
    simp only [Y, Bool.false_eq_true, ↓reduceIte]
    rw [← add_div, show l i - f i z + (f i z - u i) = - w i by dsimp [w]; ring,
      neg_div, div_self (hw i).ne']
  · intro i
    have hfc := hc.image (f i).continuous
    have hfn : (f i '' K).Nonempty := Set.image_nonempty.mpr hne
    let L := sInf (f i '' K)
    let U := sSup (f i '' K)
    have hL : (⨆ z : K, Y i false z) = (l i - L) / w i := by
      apply IsGreatest.csSup_eq
      constructor
      · obtain ⟨x, hx, he⟩ := hfc.sInf_mem hfn
        exact ⟨⟨x, hx⟩, by simp [Y, L, he]⟩
      · rintro _ ⟨z, rfl⟩
        exact div_le_div_of_nonneg_right (sub_le_sub_left
          (csInf_le hfc.bddBelow (Set.mem_image_of_mem (f i) z.property)) _) (hw i).le
    have hU : (⨆ z : K, Y i true z) = (U - u i) / w i := by
      apply IsGreatest.csSup_eq
      constructor
      · obtain ⟨x, hx, he⟩ := hfc.sSup_mem hfn
        exact ⟨⟨x, hx⟩, by simp [Y, U, he]⟩
      · rintro _ ⟨z, rfl⟩
        exact div_le_div_of_nonneg_right (sub_le_sub_right
          (le_csSup hfc.bddAbove (Set.mem_image_of_mem (f i) z.property)) _) (hw i).le
    rw [hL, hU, inv_div]
    change _ = (U - L) / w i - 1
    rw [← add_div, show l i - L + (U - u i) = (U - L) - w i by dsimp [w]; ring,
      sub_div, div_self (hw i).ne']
  · intro ω
    let F : Vec d → Vec n := fun x i => Y i (ω i) x
    have hcv : Convex ℝ (F '' K) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, hv hx hy ha hb hab, ?_⟩
      ext i
      simp only [F, Y, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases ω i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linear_combination (-l i / w i) * hab
      · linear_combination (u i / w i) * hab
    have hd : ∀ y ∈ F '' K, ∃ i, y i ≤ 0 := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hli, hui⟩ := hcover x hx
      refine ⟨i, ?_⟩
      dsimp only [F, Y]
      cases ω i
      · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hli) (hw i).le
      · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hui) (hw i).le
    obtain ⟨q, hq, hp, hqF⟩ := separate_orthant hcv (Set.image_nonempty.mpr hne) hd
    exact ⟨q, hq, hp, fun z => hqF (F z) (Set.mem_image_of_mem F z.property)⟩

open Filter Topology

/-- Section 6. Apply the positive-width conclusion to the intervals
`[l i - δ, u i + δ]` and let the common enlargement decrease to zero. -/
theorem plank_of_tests (h : CompactTests) : Bang.AffinePlankConjecture := by
  intro d n K hc hv hi f l u hf hlu hcover
  let P (δ : ℝ) := ∑ i, ((u i + δ) - (l i - δ)) /
    (sSup (f i '' K) - sInf (f i '' K))
  have hp : Continuous P := by unfold P; fun_prop
  have ht : Tendsto P (𝓝[>] 0) (𝓝 (∑ i, (u i - l i) /
      (sSup (f i '' K) - sInf (f i '' K)))) := by
    simpa [P] using (hp.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  apply plank_positive h hc hv hi f (fun i => l i - δ) (fun i => u i + δ) hf
  · intro i
    linarith only [hlu i, hδ]
  · intro x hx
    obtain ⟨i, hl, hu⟩ := hcover x hx
    exact ⟨i, (sub_le_self _ hδ.le).trans hl, hu.trans (le_add_of_nonneg_right hδ.le)⟩

end Bang

end

/-! ## 9. Support functions -/

section

/-!
## The support functions and their inward derivatives (Sections 4, 5 and 7.1)

The body is the compact index space Z. In a word we integrate only the
signed letters. The remaining terms of H are exactly the independent
linear terms of (H3), so their integrals have already been evaluated.
-/
noncomputable section
namespace Bang
open Bang.Basic Finset Function Filter Topology
variable {n : ℕ} {Z : Type} (Y : Fin n → Bool → Z → ℝ)

theorem lin_step (ω : Fin n → Bool) (z : Z) (x : Vec n) (i : Fin n) (r : ℝ) :
    lin Y ω z (x + r • Pi.single i 1) = lin Y ω z x + r * Y i (ω i) z := by
  simp [lin, Pi.single_apply, add_mul, sum_add_distrib]

theorem lin_change (ω : Fin n → Bool) (z : Z) (x : Vec n) (i : Fin n) (s : Bool)
    (hx : x i = 0) : lin Y (update ω i s) z x = lin Y ω z x := by
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h, hx]
  · simp [h]

theorem H_change (ω : Fin n → Bool) (x : Vec n) (i : Fin n) (s : Bool)
    (hx : x i = 0) : H Y (update ω i s) x = H Y ω x := by
  unfold H
  exact iSup_congr fun z => lin_change Y ω z x i s hx

theorem dens_change (ω : Fin n → Bool) (x : Vec n) (i : Fin n) (s : Bool)
    (hx : x i = 0) : dens Y (update ω i s) x = dens Y ω x := by
  rw [dens, dens, H_change Y ω x i s hx]

@[simp] theorem H_origin [Nonempty Z] (ω : Fin n → Bool) : H Y ω 0 = 0 := by
  simp [H, lin]

@[simp] theorem dens_origin [Nonempty Z] (ω : Fin n → Bool) : dens Y ω 0 = 1 := by
  simp [dens]

theorem dens_pos (ω : Fin n → Bool) (x : Vec n) : 0 < dens Y ω x := Real.exp_pos _

/-- The derivative of H on entering the facet in direction i. -/
def inward (ω : Fin n → Bool) (x : Vec n) (i : Fin n) : ℝ :=
  derivWithin (fun t : ℝ => H Y ω (x + t • Pi.single i 1)) (Set.Ici 0) 0

/-- The corresponding derivative of the density, with the opposite sign. -/
def change (ω : Fin n → Bool) (i : Fin n) (x : Vec n) : ℝ :=
  -(dens Y ω x * inward Y ω x i)

variable [TopologicalSpace Z] (hc : ∀ i s, Continuous (Y i s))
include hc

private theorem clin (ω : Fin n → Bool) (x : Vec n) :
    Continuous (fun z => lin Y ω z x) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (hc i (ω i))

variable [CompactSpace Z]

theorem lin_le (ω : Fin n → Bool) (z : Z) (x : Vec n) : lin Y ω z x ≤ H Y ω x :=
  le_ciSup (isCompact_range (clin Y hc ω x)).bddAbove z

variable [Nonempty Z]

theorem attains (ω : Fin n → Bool) (x : Vec n) : ∃ z, lin Y ω z x = H Y ω x := by
  obtain ⟨z, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (clin Y hc ω x).continuousOn
  exact ⟨z, le_antisymm (lin_le Y hc ω z x) (ciSup_le fun w => hm (Set.mem_univ w))⟩

theorem H_convex (ω : Fin n → Bool) : ConvexOn ℝ Set.univ (H Y ω) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ciSup_le fun z => ?_⟩
  calc
    lin Y ω z (a • x + b • y) = a * lin Y ω z x + b * lin Y ω z y := by
      simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (lin_le Y hc ω z x) ha)
        (mul_le_mul_of_nonneg_left (lin_le Y hc ω z y) hb)

theorem dens_cont (ω : Fin n → Bool) : Continuous (dens Y ω) :=
  (continuousOn_univ.mp ((H_convex Y hc ω).continuousOn isOpen_univ)).neg.rexp

theorem dens_mid (ω : Fin n → Bool) : MPL (dens Y ω) := by
  intro x y
  apply Real.sqrt_le_iff.mpr
  refine ⟨(dens_pos Y ω _).le, ?_⟩
  rw [smul_add, dens, dens, dens, sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h := (H_convex Y hc ω).2 (Set.mem_univ x) (Set.mem_univ y)
    (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  linarith only [h]

theorem inward_has (ω : Fin n → Bool) (x : Vec n) (i : Fin n) :
    HasDerivWithinAt (fun t : ℝ => H Y ω (x + t • Pi.single i 1))
      (inward Y ω x i) (Set.Ici 0) 0 := by
  have cv : ConvexOn ℝ Set.univ (fun t : ℝ => H Y ω (x + t • Pi.single i 1)) := by
    refine ⟨convex_univ, fun r _ s _ a b ha hb hab => ?_⟩
    have e : x + (a • r + b • s) • (Pi.single i 1 : Vec n) =
        a • (x + r • Pi.single i 1) + b • (x + s • Pi.single i 1) := by
      rw [add_smul, smul_assoc, smul_assoc, smul_add, smul_add, add_add_add_comm,
        ← add_smul, hab, one_smul]
    dsimp only
    rw [e]
    exact (H_convex Y hc ω).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  exact (cv.hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := 0) (by simp)).Ici_of_Ioi.differentiableWithinAt.hasDerivWithinAt

theorem change_has (ω : Fin n → Bool) (i : Fin n) (x : Vec n) :
    HasDerivWithinAt (fun r : ℝ => dens Y ω (x + r • Pi.single i 1))
      (change Y ω i x) (Set.Ici 0) 0 := by
  simpa only [dens, change, Pi.neg_apply, zero_smul, add_zero, mul_neg] using
    (inward_has Y hc ω x i).neg.exp

/-- A maximizer on the facet gives a lower bound for the right derivative. -/
theorem inward_ge (ω : Fin n → Bool) (z : Z) (x : Vec n) (i : Fin n)
    (hz : lin Y ω z x = H Y ω x) : Y i (ω i) z ≤ inward Y ω x i := by
  have h := (inward_has Y hc ω x i)
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope,
    Set.sdiff_singleton_eq_self (by simp)] at h
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [slope_def_field, sub_zero, zero_smul, add_zero, le_div_iff₀ hr']
  have e := lin_le Y hc ω z (x + r • Pi.single i 1)
  rw [lin_step, hz] at e
  linarith only [e]

/-- Proposition 4(b) pointwise. Use the very same maximizer for both signs. -/
theorem line_point (hy : ∀ i z, Y i false z + Y i true z = -1)
    (ω : Fin n → Bool) (i : Fin n) (x : Vec n) (hx : x i = 0) :
    change Y (update ω i true) i x + change Y (update ω i false) i x ≤ dens Y ω x := by
  obtain ⟨z, hz⟩ := attains Y hc ω x
  have ge (s : Bool) : Y i s z ≤ inward Y (update ω i s) x i := by
    have h := inward_ge Y hc (update ω i s) z x i (by
      rw [H_change Y ω x i s hx, lin_change Y ω z x i s hx, hz])
    rwa [update_self] at h
  have h := mul_le_mul_of_nonneg_left (add_le_add (ge false) (ge true)) (dens_pos Y ω x).le
  rw [hy] at h
  simp only [change, dens_change Y ω x i _ hx]
  linarith only [h]

/-- Proposition 4(c) on an axis. -/
theorem inward_origin (ω : Fin n → Bool) (i : Fin n) :
    inward Y ω 0 i = ⨆ z, Y i (ω i) z := by
  let a := ⨆ z, Y i (ω i) z
  have e (r : ℝ) (hr : 0 ≤ r) : H Y ω (0 + r • Pi.single i 1) = r * a := by
    have hl (z : Z) : lin Y ω z (0 + r • Pi.single i 1) = r * Y i (ω i) z := by
      rw [lin_step]; simp [lin]
    show (⨆ z, lin Y ω z (0 + r • Pi.single i 1)) = _
    simp_rw [hl]
    refine le_antisymm (ciSup_le fun z => mul_le_mul_of_nonneg_left
      (le_ciSup (isCompact_range (hc i (ω i))).bddAbove z) hr) ?_
    obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (hc i (ω i)).continuousOn
    have ha : a ≤ Y i (ω i) z := ciSup_le fun w => hz (Set.mem_univ w)
    exact (mul_le_mul_of_nonneg_left ha hr).trans
      (le_ciSup (isCompact_range (continuous_const.mul (hc i (ω i)))).bddAbove z)
  have d : HasDerivWithinAt (fun r : ℝ => H Y ω (0 + r • Pi.single i 1)) a (Set.Ici 0) 0 := by
    have h : HasDerivAt (fun r : ℝ => r * a) a 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const a
    exact h.hasDerivWithinAt.congr e (e _ le_rfl)
  exact d.derivWithin (uniqueDiffWithinAt_Ici _)

end Bang
end

end

/-! ## 10. Growth along a separating ray -/

section

/-! Proposition 2. Take the outer integral in a coordinate in which the
separating vector is largest. On each slice we can fit a translate of a
unit box in the remaining coordinates. -/

noncomputable section
namespace Bang
open Bang.Basic Finset Filter Function
variable {n : ℕ}

/-- Bound the integral from below by restricting each coordinate to a unit interval. -/
private lemma cube_lower {f : Vec n → ℝ} (hf : Continuous f) (hpos : ∀ y, 0 < f y)
    {T : ℝ} (hT : 0 < T) {a : Vec n} (ha : ∀ i, 0 ≤ a i) (hat : ∀ i, a i + 1 ≤ T)
    {b : ℝ} (hb : ∀ y : Vec n, (∀ i, y i ∈ Set.Icc (a i) (a i + 1)) → b ≤ f y)
    (S : Finset (Fin n)) (x : Vec n)
    (hx : ∀ i ∈ S, x i = 0) (hx' : ∀ i ∉ S, x i ∈ Set.Icc (a i) (a i + 1)) :
    b ≤ cut T S f x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [cut_empty]
    exact hb x fun i => hx' i (Finset.notMem_empty _)
  | @insert i S hi ih =>
    rw [cut_insert T hi hf, hx i (Finset.mem_insert_self _ _)]
    let g (t : ℝ) := cut T S f (update x i t)
    have hg : Continuous g := by
      exact (cut_continuous T S hf).comp (by fun_prop : Continuous (fun t => update x i t))
    have hzero (t : ℝ) (j : Fin n) (hj : j ∈ S) : update x i t j = 0 := by
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [update_of_ne hji, hx j (Finset.mem_insert_of_mem hj)]
    have hnon (t : ℝ) : 0 ≤ g t :=
      (cut_pos T S hf hpos (update x i t) fun j hj => (hzero t j hj).symm ▸ hT).le
    have hsub (t : ℝ) (ht : t ∈ Set.Icc (a i) (a i + 1)) : b ≤ g t := by
      refine ih (update x i t) (hzero t) ?_
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa using ht
      · rw [update_of_ne hji]
        exact hx' j (by simpa [hji] using hj)
    calc
      b = ∫ _ in a i..a i + 1, b := by simp
      _ ≤ ∫ t in a i..a i + 1, g t := intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (hg.intervalIntegrable _ _) hsub
      _ ≤ ∫ t in (0:ℝ)..T, g t := intervalIntegral.integral_mono_interval
        (ha i) (by linarith) (hat i) (Filter.Eventually.of_forall hnon) (hg.intervalIntegrable _ _)

/-- A continuous positive density which does not decrease along a nonzero
nonnegative ray has at least linear mass in the growing boxes. -/
private theorem ray_lower {f : Vec n → ℝ} (hf : Continuous f) (hp : ∀ y, 0 < f y)
    (q : Vec n) (hq : ∀ i, 0 ≤ q i) (hne : ∃ i, 0 < q i)
    (hinc : ∀ (x : Vec n) (s : ℝ), 0 ≤ s → f x ≤ f (x + s • q)) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 1 ≤ T → (T - 1) * b ≤ cut T univ f 0 := by
  obtain ⟨k, hk⟩ := hne
  obtain ⟨j, _, hmax⟩ := univ.exists_max_image q ⟨k, mem_univ k⟩
  have hj : 0 < q j := hk.trans_le (hmax k (mem_univ k))
  obtain ⟨x₀, _, hmin⟩ := (isCompact_Icc (a := (0 : Vec n)) (b := 1)).exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hf.continuousOn
  refine ⟨f x₀, hp _, ?_⟩
  intro T hT
  let S : Finset (Fin n) := univ.erase j
  let g (t : ℝ) := cut T S f (update 0 j t)
  have hg : Continuous g :=
    (cut_continuous T S hf).comp (by fun_prop : Continuous (fun t : ℝ => update (0 : Vec n) j t))
  have hzero (t : ℝ) (i : Fin n) (hi : i ∈ S) : update (0 : Vec n) j t i = 0 :=
    update_of_ne (mem_erase.mp hi).1 _ _
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hnon (t : ℝ) : 0 ≤ g t :=
    (cut_pos T S hf hp _ (fun i hi => (hzero t i hi).symm ▸ hT')).le
  have hslice (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (T - 1)) : f x₀ ≤ g t := by
    let r := t / q j
    have hr : 0 ≤ r := div_nonneg ht.1 hj.le
    have hrj : r * q j = t := div_mul_cancel₀ t hj.ne'
    have hfit (i : Fin n) : (r • q) i + 1 ≤ T := by
      have h := mul_le_mul_of_nonneg_left (hmax i (mem_univ i)) hr
      change r * q i + 1 ≤ T
      linarith only [h, hrj, ht.2]
    refine cube_lower hf hp hT' (a := r • q) (fun i => mul_nonneg hr (hq i))
      hfit ?_ S _ (hzero t) ?_
    · intro y hy
      have hmem : y - r • q ∈ Set.Icc (0 : Vec n) 1 := by
        constructor
        · exact fun i => sub_nonneg.mpr (hy i).1
        · intro i
          change y i - (r • q) i ≤ 1
          linarith only [(hy i).2]
      exact (hmin hmem).trans (by simpa using hinc (y - r • q) r hr)
    · intro i hi
      have he : i = j := by simpa [S] using hi
      subst i
      rw [update_self, Pi.smul_apply, smul_eq_mul, hrj]
      exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have h0 : 0 ≤ T - 1 := sub_nonneg.mpr hT
  calc
    (T - 1) * f x₀ = ∫ _ in (0:ℝ)..(T-1), f x₀ := by simp
    _ ≤ ∫ t in (0:ℝ)..(T-1), g t := intervalIntegral.integral_mono_on h0
      intervalIntegrable_const (hg.intervalIntegrable _ _) hslice
    _ ≤ ∫ t in (0:ℝ)..T, g t := intervalIntegral.integral_mono_interval le_rfl h0
      (sub_le_self _ zero_le_one) (Filter.Eventually.of_forall hnon) (hg.intervalIntegrable _ _)
    _ = cut T univ f 0 := by
      have he := cut_insert T (notMem_erase j (univ : Finset (Fin n))) hf 0
      rw [insert_erase (mem_univ _)] at he
      exact he.symm

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (Y : Fin n → Bool → Z → ℝ) (hc : ∀ i s, Continuous (Y i s))
    (ω : Fin n → Bool) (hf : Continuous (dens Y ω))
    (q : Vec n) (hq : ∀ i, 0 ≤ q i) (hne : ∃ i, 0 < q i)
    (hsep : ∀ z, lin Y ω z q ≤ 0)

include hc hf hq hne hsep

/-- Proposition 2, quantitative form. -/
theorem mass_linear :
    ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 1 ≤ T → (T - 1) * b ≤ cut T univ (dens Y ω) 0 := by
  refine ray_lower hf (fun _ => Real.exp_pos _) q hq hne ?_
  intro x s hs
  have hc' : Continuous (fun z => lin Y ω z x) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hc i (ω i))
  have hb : BddAbove (Set.range fun z => lin Y ω z x) := (isCompact_range hc').bddAbove
  refine Real.exp_le_exp.mpr (neg_le_neg (ciSup_le fun z => ?_))
  calc
    lin Y ω z (x + s • q) = lin Y ω z x + s * lin Y ω z q := by
      simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ lin Y ω z x := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs (hsep z))
    _ ≤ H Y ω x := le_ciSup hb z

/-- For each complete word of a covering, its reciprocal mass tends to zero
because the mass itself tends to infinity. -/
theorem divergent :
    Tendsto (fun T : ℝ => cut T univ (dens Y ω) 0) atTop atTop := by
  obtain ⟨b, hb, h⟩ := mass_linear Y hc ω hf q hq hne hsep
  refine tendsto_atTop_mono' atTop (f₁ := fun T : ℝ => (T - 1) * b) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using h T hT
  · exact (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).atTop_mul_const hb

end Bang
end

end

/-! ## 11. One-dimensional transport -/

section

/-! The one-dimensional midpoint inequality via inverse distribution functions. -/

namespace Bang.Basic

open Set Filter Topology Function

private lemma primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun u => ∫ t in a..u, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- The inverse of the normalized cumulative integral runs from `a` to `b`. -/
private lemma quantile {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : Continuous f)
    (hp : ∀ t, 0 < f t) :
    let F := ∫ t in a..b, f t
    0 < F ∧ ∃ x : ℝ → ℝ, x 0 = a ∧ x 1 = b ∧ ContinuousOn x (Icc 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (F / f (x t)) t := by
  intro F
  have hF : 0 < F := intervalIntegral.integral_pos hab hf.continuousOn
    (fun t _ => (hp t).le) ⟨a, left_mem_Icc.mpr hab.le, hp _⟩
  let P := fun u => (∫ t in a..u, f t) / F
  have hd (u : ℝ) : HasDerivAt P (f u / F) u := (primitive_deriv hf a u).div_const F
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hm : StrictMono P := strictMono_of_deriv_pos fun u => by
    rw [(hd u).deriv]
    exact div_pos (hp u) hF
  have ha : P a = 0 := by simp [P]
  have hb : P b = 1 := div_self hF.ne'
  let x := invFun P
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, P (x t) = t := by
    intro t ht
    rw [← ha, ← hb] at ht
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc hab.le hc.continuousOn ht
    exact invFun_eq ⟨u, hu⟩
  have hc' : ContinuousOn x (Icc 0 1) := by
    apply (hm.isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected).continuousOn_iff.mpr
    exact continuous_id.continuousOn.congr fun t ht => hr t ht
  refine ⟨hF, x, hm.injective ((hr 0 (by simp)).trans ha.symm),
    hm.injective ((hr 1 (by simp)).trans hb.symm), hc', ?_⟩
  intro t ht
  have hn := Icc_mem_nhds ht.1 ht.2
  rw [← inv_div]
  exact (hd (x t)).of_local_left_inverse (hc'.continuousAt hn)
    (div_pos (hp _) hF).ne' ((eventually_mem_set.mpr hn).mono hr)

private lemma transport_ineq {A B C F G : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hf : 0 < F) (hg : 0 < G) (hc : Real.sqrt (A * B) ≤ C) :
    Real.sqrt (F * G) ≤ C * ((F / A + G / B) / 2) := by
  have ham : Real.sqrt (F / A * (G / B)) ≤ (F / A + G / B) / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [sq_nonneg (F / A - G / B)]⟩
  have h := mul_le_mul hc ham (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hc)
  rw [← Real.sqrt_mul (mul_pos ha hb).le, mul_mul_mul_comm,
    mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] at h
  exact h

/-- One-dimensional midpoint inequality with a common upper endpoint. -/
theorem midpoint_integral {a b T : ℝ} {f g h : ℝ → ℝ} (ha : a < T) (hb : b < T)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf' : ∀ t, 0 < f t) (hg' : ∀ t, 0 < g t)
    (hm : ∀ t u, Real.sqrt (f t * g u) ≤ h ((t+u)/2)) :
    Real.sqrt ((∫ t in a..T, f t) * (∫ t in b..T, g t)) ≤ ∫ t in (a+b)/2..T, h t := by
  let F := ∫ t in a..T, f t
  let G := ∫ t in b..T, g t
  obtain ⟨hF, x, hx₀, hx₁, hxc, hxd⟩ := quantile ha hf hf'
  obtain ⟨hG, y, hy₀, hy₁, hyc, hyd⟩ := quantile hb hg hg'
  let z := fun t => (x t + y t)/2
  let H := fun u => ∫ s in (a+b)/2..u, h s
  have hc : Continuous H :=
    continuous_iff_continuousAt.mpr fun u => (primitive_deriv hh _ u).continuousAt
  have hcm : ContinuousOn (H ∘ z) (Icc 0 1) :=
    hc.comp_continuousOn ((hxc.add hyc).div_const 2)
  let d := fun t => h (z t) * ((F / f (x t) + G / g (y t)) / 2)
  have hdm (t) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (H ∘ z) (d t) t :=
    (primitive_deriv hh _ (z t)).comp t (((hxd t ht).add (hyd t ht)).div_const 2)
  obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope _ d zero_lt_one hcm hdm
  have hz : z 1 = T := by simp only [z, hx₁, hy₁]; ring
  have hz' : z 0 = (a+b)/2 := by simp only [z, hx₀, hy₀]
  have hle : Real.sqrt (F * G) ≤ d t :=
    transport_ineq (hf' _) (hg' _) hF hG (hm _ _)
  rw [he] at hle
  simpa only [Function.comp_apply, hz, hz', H, intervalIntegral.integral_same,
    sub_zero, div_one] using hle

end Bang.Basic

end

/-! ## 12. Prékopa's inequality on boxes -/

section

namespace Bang.Basic

open Function

variable {n : ℕ}

/-- Iterating the one-dimensional midpoint inequality preserves midpoint
log-concavity as the lower endpoints of the integrals vary. -/
theorem cut_mid (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) (hm : MPL f)
    (x y : Vec n) (hx : ∀ i ∈ S, x i < T) (hy : ∀ i ∈ S, y i < T) :
    Real.sqrt (cut T S f x * cut T S f y) ≤ cut T S f ((2 : ℝ)⁻¹ • (x+y)) := by
  induction S using Finset.induction_on generalizing x y with
  | empty => simpa only [cut_empty] using hm x y
  | @insert i S hi ih =>
    have lower {z : Vec n} (hz : ∀ j ∈ insert i S, z j < T) (t : ℝ) :
        ∀ j ∈ S, update z i t j < T := by
      intro j hj
      rw [update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
      exact hz j (Finset.mem_insert_of_mem hj)
    have hc (z : Vec n) : Continuous (fun t => cut T S f (update z i t)) :=
      (cut_continuous T S hf).comp (continuous_const.update i continuous_id)
    have hmid (t u : ℝ) :
        Real.sqrt (cut T S f (update x i t) * cut T S f (update y i u)) ≤
          cut T S f (update ((2 : ℝ)⁻¹ • (x+y)) i ((t+u)/2)) := by
      rw [div_eq_inv_mul, ← smul_eq_mul (2 : ℝ)⁻¹, update_smul, update_add]
      exact ih _ _ (lower hx t) (lower hy u)
    rw [cut_insert T hi hf, cut_insert T hi hf, cut_insert T hi hf,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact midpoint_integral (hx i (Finset.mem_insert_self _ _)) (hy i (Finset.mem_insert_self _ _))
      (hc x) (hc y) (hc _) (fun t => cut_pos T S hf hp _ (lower hx t))
      (fun u => cut_pos T S hf hp _ (lower hy u)) hmid

end Bang.Basic

end

/-! ## 13. A uniform bound for difference quotients -/

section

/-! The coordinate difference quotients on a finite box have a common
bound. This is the domination needed in Lemma 7(b). -/

noncomputable section
namespace Bang
open Bang.Basic Finset

private theorem exp_diff_le {a b d M : ℝ} (hd : 0 ≤ d) (hab : b ≤ a + d)
    (hM : Real.exp (-a) ≤ M) : Real.exp (-a) - Real.exp (-b) ≤ d * M := by
  have h := Real.add_one_le_exp (-b - -a)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  calc
    Real.exp (-a) - Real.exp (-b) ≤ (b - a) * Real.exp (-a) := by linarith only [h]
    _ ≤ d * Real.exp (-a) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ d * M := mul_le_mul_of_nonneg_left hM hd

/-- The change of the support function in a coordinate is bounded by
the coordinate displacement times the largest absolute coefficient. -/
private theorem H_variation {n : ℕ} {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (Y : Fin n → Bool → Z → ℝ) (hc : ∀ i s, Continuous (Y i s)) (ω : Fin n → Bool)
    (i : Fin n) {K : ℝ} (hK : ∀ z, |Y i (ω i) z| ≤ K) (x : Vec n) {r : ℝ} (hr : 0 ≤ r) :
    H Y ω (x + r • Pi.single i 1) ≤ H Y ω x + r * K ∧
      H Y ω x ≤ H Y ω (x + r • Pi.single i 1) + r * K := by
  have hsup (y : Vec n) (z : Z) : lin Y ω z y ≤ H Y ω y := by
    have hc' : Continuous (fun w => lin Y ω w y) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (hc j (ω j))
    exact le_ciSup (isCompact_range hc').bddAbove z
  have hadd (z : Z) : lin Y ω z (x + r • Pi.single i 1) =
      lin Y ω z x + r * Y i (ω i) z := by
    simp [lin, Pi.single_apply, add_mul, sum_add_distrib, mul_ite, ite_mul]
  constructor
  · apply ciSup_le
    intro z
    rw [hadd]
    exact add_le_add (hsup x z) (mul_le_mul_of_nonneg_left (abs_le.mp (hK z)).2 hr)
  · apply ciSup_le
    intro z
    have h := hsup (x + r • Pi.single i 1) z
    rw [hadd] at h
    linarith only [h, mul_le_mul_of_nonneg_left (abs_le.mp (hK z)).1 hr]

theorem dens_bound {n : ℕ} {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (Y : Fin n → Bool → Z → ℝ) (hc : ∀ i s, Continuous (Y i s)) (ω : Fin n → Bool)
    (hf : Continuous (dens Y ω)) (T : ℝ) (i : Fin n) :
    ∃ C : ℝ, ∀ x : Vec n, (∀ j, x j ∈ Set.Icc 0 T) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |(dens Y ω (x + r • Pi.single i 1) - dens Y ω x) / r| ≤ C := by
  obtain ⟨K, hK⟩ := (isCompact_range (hc i (ω i)).abs).bddAbove
  have hK' (z : Z) : |Y i (ω i) z| ≤ K := hK (Set.mem_range_self z)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK' (Classical.arbitrary Z))
  let box := Set.Icc (0 : Vec n) (fun _ => T + 1)
  obtain ⟨M, hM⟩ := (show IsCompact box from isCompact_Icc).bddAbove_image hf.continuousOn
  refine ⟨K * M, ?_⟩
  intro x hx r hr hr'
  have h0 : x ∈ box := ⟨fun j => (hx j).1, fun j => (hx j).2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have h1 : x + r • Pi.single i 1 ∈ box := by
    constructor
    · intro j
      by_cases hj : j = i
      · simp [hj, add_nonneg (hx i).1 hr.le]
      · simp [hj, (hx j).1]
    · intro j
      by_cases hj : j = i
      · simp [hj, add_le_add (hx i).2 hr']
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_eq_right hj,
          mul_zero, add_zero]
        exact (hx j).2.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hub, hlb⟩ := H_variation Y hc ω i hK' x hr.le
  have hd : 0 ≤ r * K := mul_nonneg hr.le hK0
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm (K * M), ← mul_assoc, abs_le]
  constructor
  · rw [neg_le, neg_sub]
    exact exp_diff_le hd hub (hM (Set.mem_image_of_mem _ h0))
  · exact exp_diff_le hd hlb (hM (Set.mem_image_of_mem _ h1))

end Bang
end

end

/-! ## 14. Differentiation on a facet -/

section

/-! Dominated convergence on a face. We use the original order of iterated
integration even for the normal derivatives, which need not be continuous. -/

noncomputable section
namespace Bang
open Bang.Basic Finset Function MeasureTheory Filter Topology
variable {n : ℕ} {T : ℝ}

private lemma in_box {x : Vec n} (hx : ∀ j, x j ∈ Set.Icc 0 T) (j : Fin n)
    {t : ℝ} (ht : t ∈ Set.uIoc (x j) T) : ∀ k, update x j t k ∈ Set.Icc 0 T := by
  rw [Set.uIoc_of_le (hx j).2] at ht
  intro k
  by_cases h : k = j
  · subst k
    rw [update_self]
    exact ⟨(hx j).1.trans ht.1.le, ht.2⟩
  · rw [update_of_ne h]
    exact hx k

private lemma cutList_bound {C : ℝ} (hc : 0 ≤ C) (ht : 0 < T)
    (l : List (Fin n)) {f : Vec n → ℝ} (hb : ∀ y : Vec n, (∀ j, y j ∈ Set.Icc 0 T) → |f y| ≤ C)
    (x : Vec n) (hx : ∀ j, x j ∈ Set.Icc 0 T) :
    ‖cutList T f l x‖ ≤ C * T ^ l.length := by
  induction l generalizing x with
  | nil => simpa [cutList] using hb x hx
  | cons j l ih =>
    rw [cutList, List.length_cons, pow_succ, ← mul_assoc]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * T ^ l.length) (fun t h => ih _ (in_box hx j h))) ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (hx j).2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hx j).1) (by positivity)

private lemma cutList_limit (ht : 0 < T) (l : List (Fin n))
    {F : ℝ → Vec n → ℝ} (hf : ∀ r, Continuous (F r)) {g : Vec n → ℝ}
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : Vec n, (∀ j, y j ∈ Set.Icc 0 T) → |F r y| ≤ C)
    (x : Vec n) (hx : ∀ j, x j ∈ Set.Icc 0 T)
    (hl : ∀ y : Vec n, (∀ j, y j ∈ Set.Icc 0 T) → (∀ j ∉ l, y j = x j) →
      Tendsto (fun r => F r y) (𝓝[>] 0) (𝓝 (g y))) :
    Tendsto (fun r => cutList T (F r) l x) (𝓝[>] 0) (𝓝 (cutList T g l x)) := by
  induction l generalizing x with
  | nil => simpa only [cutList] using hl x hx (fun _ _ => rfl)
  | cons j l ih =>
    simp only [cutList]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C * T ^ l.length) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun r => Continuous.aestronglyMeasurable ?_
      exact (cutList_continuous T l (hf r)).comp (continuous_const.update j continuous_id)
    · filter_upwards [hb] with r hr
      exact Eventually.of_forall fun t h => cutList_bound hc ht l hr _ (in_box hx j h)
    · refine Eventually.of_forall fun t h => ih _ (in_box hx j h) ?_
      intro y hy hy'
      apply hl y hy
      intro k hk
      simp only [List.mem_cons, not_or] at hk
      rw [hy' k hk.2, update_of_ne hk.1]

private lemma cut_limit (ht : 0 < T) (S : Finset (Fin n))
    {F : ℝ → Vec n → ℝ} (hf : ∀ r, Continuous (F r)) {g : Vec n → ℝ}
    {C : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : Vec n, (∀ j, y j ∈ Set.Icc 0 T) → |F r y| ≤ C)
    (hl : ∀ y : Vec n, (∀ j, y j ∈ Set.Icc 0 T) → (∀ j ∉ S, y j = 0) →
      Tendsto (fun r => F r y) (𝓝[>] 0) (𝓝 (g y))) :
    Tendsto (fun r => cut T S (F r) 0) (𝓝[>] 0) (𝓝 (cut T S g 0)) := by
  have hx : ∀ j, (0 : Vec n) j ∈ Set.Icc 0 T := fun _ => ⟨le_rfl, ht.le⟩
  obtain ⟨r, hr⟩ := hb.exists
  apply cutList_limit ht S.toList hf ((abs_nonneg _).trans (hr 0 hx)) hb 0 hx
  simpa using hl

private lemma cut_translation (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ}
    (hf : Continuous f) (u : Vec n) (hu : ∀ j ∈ S, u j = 0) (x : Vec n) :
    cut T S (fun y => f (y+u)) x = cut T S f (x+u) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert j S hj ih =>
    have huv : u j = 0 := hu j (mem_insert_self _ _)
    have hus : ∀ k ∈ S, u k = 0 := fun _ h => hu _ (mem_insert_of_mem h)
    have hc : Continuous (fun y => f (y + u)) := by fun_prop
    rw [cut_insert T hj hc, cut_insert T hj hf,
      Pi.add_apply, huv, add_zero]
    apply intervalIntegral.integral_congr
    intro t _
    have e : update x j t + u = update (x+u) j t := by
      have := update_add x u j t (u j)
      rw [update_eq_self, huv, add_zero] at this
      exact this.symm
    exact (ih hus _).trans (congrArg _ e)

private def quot (i : Fin n) (f : Vec n → ℝ) (r : ℝ) (x : Vec n) :=
  (f (x + r • Pi.single i 1) - f x) / r

private lemma quot_cont (i : Fin n) {f : Vec n → ℝ} (hf : Continuous f) (r : ℝ) :
    Continuous (quot i f r) := by unfold quot; fun_prop

private lemma quot_lim {i : Fin n} {f g : Vec n → ℝ}
    (hg : ∀ x, HasDerivWithinAt (fun r : ℝ => f (x + r • Pi.single i 1)) (g x) (Set.Ici 0) 0)
    (x : Vec n) : Tendsto (fun r => quot i f r x) (𝓝[>] 0) (𝓝 (g x)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (hg x)
  rw [Set.Ici_sdiff_left] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  simp only [quot, slope_def_field, zero_smul, add_zero, sub_zero]

private lemma quot_cut_lim (ht : 0 < T) (S : Finset (Fin n)) (i : Fin n)
    {f g : Vec n → ℝ} (hf : Continuous f)
    (hg : ∀ x, HasDerivWithinAt (fun r : ℝ => f (x + r • Pi.single i 1)) (g x) (Set.Ici 0) 0)
    (hb : ∃ C : ℝ, ∀ x : Vec n, (∀ j, x j ∈ Set.Icc 0 T) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |(f (x + r • Pi.single i 1) - f x) / r| ≤ C) :
    Tendsto (fun r => cut T S (quot i f r) 0) (𝓝[>] 0) (𝓝 (cut T S g 0)) := by
  obtain ⟨C, hC⟩ := hb
  refine cut_limit ht S (quot_cont i hf) (C := C) ?_ (fun x _ _ => quot_lim hg x)
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
  exact fun x hx => hC x hx r hr.1 hr.2

/-- Normal variation of the integral on a fixed facet. The derivative passes through
the iterated integral by bounded convergence, including at nonsmooth points. -/
theorem normal_integral (ht : 0 < T) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    {f : Vec n → ℝ} (hf : Continuous f) {g : Vec n → ℝ}
    (hg : ∀ x, HasDerivWithinAt (fun r : ℝ => f (x + r • Pi.single i 1)) (g x) (Set.Ici 0) 0)
    (hb : ∃ C : ℝ, ∀ x : Vec n, (∀ j, x j ∈ Set.Icc 0 T) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |(f (x + r • Pi.single i 1) - f x) / r| ≤ C) :
    HasDerivWithinAt (fun r : ℝ => cut T S f (r • Pi.single i 1)) (cut T S g 0) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  refine (quot_cut_lim ht S i hf hg hb).congr' (Eventually.of_forall fun r => ?_)
  let u : Vec n := r • Pi.single i 1
  have hu : ∀ j ∈ S, u j = 0 := by
    intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    simp [u, Pi.single_eq_of_ne hji]
  have hc : Continuous (fun y => f (y+u)) := by fun_prop
  change cut T S (fun y => (f (y+u) - f y) / r) 0 = _
  simp only [slope_def_field, zero_smul, sub_zero, div_eq_inv_mul]
  rw [cut_smul, cut_sub T S hc hf, cut_translation T S hf u hu, zero_add]

/-- Transfer an inequality between two normal derivatives and a continuous
function to the facet integrals. The minimum of the sum of the two difference
quotients and the upper bound has the same limit as the sum. -/
theorem normal_add_le (ht : 0 < T) (S : Finset (Fin n)) (i : Fin n)
    {f₁ f₂ g₁ g₂ w : Vec n → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hw : Continuous w)
    (hg₁ : ∀ x, HasDerivWithinAt (fun r : ℝ => f₁ (x + r • Pi.single i 1)) (g₁ x) (Set.Ici 0) 0)
    (hg₂ : ∀ x, HasDerivWithinAt (fun r : ℝ => f₂ (x + r • Pi.single i 1)) (g₂ x) (Set.Ici 0) 0)
    (hb₁ : ∃ C : ℝ, ∀ x : Vec n, (∀ j, x j ∈ Set.Icc 0 T) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |(f₁ (x + r • Pi.single i 1) - f₁ x) / r| ≤ C)
    (hb₂ : ∃ C : ℝ, ∀ x : Vec n, (∀ j, x j ∈ Set.Icc 0 T) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |(f₂ (x + r • Pi.single i 1) - f₂ x) / r| ≤ C)
    (hle : ∀ x : Vec n, (∀ j, x j ∈ Set.Icc 0 T) → (∀ j ∉ S, x j = 0) → g₁ x + g₂ x ≤ w x) :
    cut T S g₁ 0 + cut T S g₂ 0 ≤ cut T S w 0 := by
  have hsum := (quot_cut_lim ht S i hf₁ hg₁ hb₁).add (quot_cut_lim ht S i hf₂ hg₂ hb₂)
  obtain ⟨C₁, hC₁⟩ := hb₁
  obtain ⟨C₂, hC₂⟩ := hb₂
  let F (r : ℝ) (x : Vec n) := quot i f₁ r x + quot i f₂ r x
  have hc (r : ℝ) : Continuous (F r) := (quot_cont i hf₁ r).add (quot_cont i hf₂ r)
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y : Vec n, (∀ j, y j ∈ Set.Icc 0 T) → |F r y| ≤ C₁+C₂ := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
    intro y hy
    exact (abs_add_le _ _).trans (add_le_add (hC₁ y hy r hr.1 hr.2) (hC₂ y hy r hr.1 hr.2))
  have hu (x : Vec n) : Tendsto (fun r => F r x) (𝓝[>] 0) (𝓝 (g₁ x + g₂ x)) :=
    (quot_lim hg₁ x).add (quot_lim hg₂ x)
  have e : cut T S g₁ 0 + cut T S g₂ 0 = cut T S (fun x => g₁ x + g₂ x) 0 := by
    refine tendsto_nhds_unique ?_ (cut_limit ht S hc hb (g := fun x => g₁ x + g₂ x)
      (fun x _ _ => hu x))
    refine hsum.congr' (Eventually.of_forall fun r => ?_)
    exact (cut_add T S (quot_cont i hf₁ r) (quot_cont i hf₂ r) 0).symm
  rw [e]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Vec n)) (b := fun _ => T)).exists_bound_of_continuousOn
    hw.continuousOn
  have hm (r : ℝ) : Continuous (fun x => min (F r x) (w x)) := (hc r).min hw
  apply le_of_tendsto (cut_limit ht S hm (C := max (C₁+C₂) C) ?_ ?_)
  · exact Eventually.of_forall fun r =>
      cut_mono T S (hm r) hw 0 (fun _ _ => ht.le) (fun _ _ _ => min_le_right _ _)
  · filter_upwards [hb] with r hr
    intro x hx
    refine abs_min_le_max_abs_abs.trans (max_le_max (hr x hx) ?_)
    simpa only [Real.norm_eq_abs] using hC x ⟨fun j => (hx j).1, fun j => (hx j).2⟩
  · intro x hx hx'
    simpa only [min_eq_left (hle x hx hx')] using (hu x).min (tendsto_const_nhds (x := w x))

end Bang
end

end

/-! ## 15. Moving the corner -/

section

/-! ## Lemma 7. Derivatives at the corner

A telescoping sum moves one lower endpoint at a time. The other endpoints,
and even the fixed coordinates on a face, may move along the same path.
Continuity suffices to compute the first-order change from each such slab. -/

noncomputable section
namespace Bang
open Bang.Basic Finset Function Filter MeasureTheory
open scoped Topology Interval
variable {n : ℕ}

/-- Rescaling a shrinking interval to the unit interval computes its first variation. -/
private theorem short_interval {F : ℝ → ℝ → ℝ} (hF : Continuous (uncurry F))
    (a u : ℝ) :
    HasDerivAt (fun t => ∫ s in a..a + t * u, F t s) (u * F 0 a) 0 := by
  let G (t s : ℝ) := F t (t * u * s + a)
  have hg : Continuous (uncurry G) := by
    have hinner : Continuous (fun z : ℝ × ℝ => z.1 * u * z.2 + a) := by fun_prop
    exact hF.comp (continuous_fst.prodMk hinner)
  have hgi : Continuous (fun t => ∫ s in (0:ℝ)..1, G t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
  have heq (t : ℝ) : (∫ s in a..a + t * u, F t s) =
      t * u * ∫ s in (0:ℝ)..1, G t s := by
    change _ = (t*u) • ∫ s in (0:ℝ)..1, F t (t*u*s + a)
    rw [intervalIntegral.smul_integral_comp_mul_add]
    simp [add_comm a]
  have hlim : Tendsto (fun t => u * ∫ s in (0:ℝ)..1, G t s) (𝓝[≠] 0) (𝓝 (u * F 0 a)) := by
    have hc : Continuous (fun t => u * ∫ s in (0:ℝ)..1, G t s) := continuous_const.mul hgi
    simpa [G] using (hc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  rw [hasDerivAt_iff_tendsto_slope]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn : r ≠ 0 := hr
  simp only [slope_def_field, heq, zero_mul, sub_zero]
  field_simp

/-- Move the lower endpoint in coordinate i, allowing all the remaining
coordinates to vary in both terms. -/
private theorem one_slab (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ}
    (hf : Continuous f) (x u : Vec n) (i : Fin n) (hi : i ∈ S) :
    HasDerivAt (fun t : ℝ => cut T S f (x + t • u) -
      cut T S f (x + t • update u i 0)) (-(u i * cut T (S.erase i) f x)) 0 := by
  let F (t s : ℝ) := cut T (S.erase i) f (update (x + t • u) i s)
  have hc : Continuous (uncurry F) := by
    have hpath : Continuous (fun z : ℝ × ℝ => x + z.1 • u) := by fun_prop
    exact (cut_continuous T _ hf).comp (hpath.update i continuous_snd)
  have h := (short_interval hc (x i) (u i)).fun_neg
  have he : F 0 (x i) = cut T (S.erase i) f x := by simp [F]
  rw [he] at h
  refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
  have hcut (v : Vec n) : cut T S f v =
      ∫ s in v i..T, cut T (S.erase i) f (update v i s) := by
    simpa only [insert_erase hi] using cut_insert T (notMem_erase i S) hf v
  have hu (s : ℝ) : update (x + t • update u i 0) i s = update (x + t • u) i s := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  simp only [hcut, Pi.add_apply, Pi.smul_apply, smul_eq_mul, update_self, mul_zero, add_zero, hu]
  have hct : Continuous (F t) := hc.comp (continuous_const.prodMk continuous_id)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hct.intervalIntegrable (μ := volume) (x i) (x i + t * u i))
    (hct.intervalIntegrable (x i + t * u i) T)
  change (∫ s in x i + t * u i..T, F t s) - (∫ s in x i..T, F t s) =
    -(∫ s in x i..x i + t * u i, F t s)
  rw [← hadd]
  ring

/-- The first variation from all moving lower endpoints in P. -/
private theorem slabs (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ}
    (hf : Continuous f) (x u v : Vec n) (P : Finset (Fin n)) (hP : P ⊆ S)
    (hv : ∀ i ∈ P, v i = 0) (huv : ∀ i ∉ P, u i = v i) :
    HasDerivAt (fun t : ℝ => cut T S f (x + t • u) - cut T S f (x + t • v))
      (-(∑ i ∈ P, u i * cut T (S.erase i) f x)) 0 := by
  induction P using Finset.induction_on generalizing u with
  | empty =>
    have he : u = v := funext fun i => huv i (notMem_empty i)
    simpa only [he, sub_self, sum_empty, neg_zero] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | @insert i P hi ih =>
    have h1 := one_slab T S hf x u i (hP (mem_insert_self _ _))
    have h2 := ih (update u i 0) (fun _ hj => hP (mem_insert_of_mem hj))
      (fun j hj => hv j (mem_insert_of_mem hj)) (by
        intro j hj
        by_cases hji : j = i
        · subst j
          rw [update_self, hv i (mem_insert_self _ _)]
        · rw [update_of_ne hji, huv j (by simp [hji, hj])])
    have he : (∑ j ∈ P, update u i 0 j * cut T (S.erase j) f x) =
        ∑ j ∈ P, u j * cut T (S.erase j) f x := by
      exact sum_congr rfl fun j hj => by rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [he] at h2
    simpa only [sub_add_sub_cancel, sum_insert hi, neg_add] using h1.fun_add h2

/-- Lemma 7(a), along lines supported on the integrated coordinates. -/
theorem along (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ} (hf : Continuous f)
    (x v : Vec n) (hv : ∀ i ∉ S, v i = 0) :
    HasDerivAt (fun t : ℝ => cut T S f (x + t • v))
      (-(∑ i ∈ S, v i * cut T (S.erase i) f x)) 0 := by
  have h := slabs T S hf x v 0 S (Subset.rfl) (by simp) hv
  simpa only [smul_zero, add_zero, sub_add_cancel] using h.add_const (cut T S f x)

/-- Lemma 7(b). The normal displacement has a one-sided derivative.
The other contributions are the integrals over the codimension-two faces. -/
theorem facet (T : ℝ) (S : Finset (Fin n)) {f : Vec n → ℝ} (hf : Continuous f)
    (hs : slopeOK T S f) (u : Vec n) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i ∉ S, u i = 0)
    (i : Fin n) (hi : i ∈ S) :
    HasDerivWithinAt (fun t : ℝ => cut T (S.erase i) f (t • u))
      (-(∑ j ∈ S.erase i, u j * cut T ((S.erase i).erase j) f 0) - u i * B T S f i)
      (Set.Ici 0) 0 := by
  let e : Vec n := Pi.single i 1
  have h1 := slabs T (S.erase i) hf 0 u (u i • e) (S.erase i) Subset.rfl
    (by intro j hj; simp [e, (mem_erase.mp hj).1])
    (by
      intro j hj
      by_cases hji : j = i
      · subst j; simp [e]
      · simp [e, hji, hv j (by simpa [hji] using hj)])
  have hn : HasDerivWithinAt (fun r : ℝ => cut T (S.erase i) f (r • e))
      (-B T S f i) (Set.Ici 0) ((fun t : ℝ => t * u i) 0) := by
    simpa only [zero_mul] using hs i hi
  have h2 := hn.scomp 0 (((hasDerivAt_id' (0:ℝ)).mul_const (u i)).hasDerivWithinAt
      (s := Set.Ici 0)) (fun t ht => mul_nonneg ht (hu i))
  simpa only [Function.comp_def, zero_add, one_mul, mul_smul, sub_add_cancel,
    smul_eq_mul, mul_neg, ← sub_eq_add_neg] using h1.hasDerivWithinAt.fun_add h2

end Bang
end

end

/-! ## 16. Logarithmic gradients -/

section

/-! Proposition 3. Logarithmic gradients compared at two points of the positive orthant. -/

noncomputable section
namespace Bang
open Bang.Basic Finset Filter Topology

/-- The tangent bound for a midpoint-concave function follows by halving a chord
repeatedly and taking the limit of the slopes. -/
private theorem chord {g : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt g d 0)
    (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (g 0 + g s) / 2 ≤ g (s / 2)) :
    g 1 - g 0 ≤ d := by
  have h (k : ℕ) : ((1/2 : ℝ)^k) * (g 1 - g 0) ≤ g ((1/2 : ℝ)^k) - g 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := hm ((1/2 : ℝ)^k) ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      rw [pow_succ, ← div_eq_mul_one_div]
      linarith only [e, ih]
  have hlim : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun _ => Set.mem_Ioi.mpr (by positivity)⟩
  apply ge_of_tendsto (hd.tendsto_slope_zero_right.comp hlim)
  refine Eventually.of_forall fun k => ?_
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (1/2 : ℝ)^k)).mpr (h k)

variable {n : ℕ} {T : ℝ} {S : Finset (Fin n)} {f : Vec n → ℝ}

/-- Pair the vector v with the list of facet masses at x. -/
private def pairJ (T : ℝ) (S : Finset (Fin n)) (f : Vec n → ℝ) (x v : Vec n) : ℝ :=
  ∑ i ∈ S, v i * cut T (S.erase i) f x

private theorem tangent (hf : Continuous f) (hp : ∀ x, 0 < f x) (hm : MPL f)
    (x v : Vec n) (hv : ∀ i ∉ S, v i = 0)
    (hx : ∀ i ∈ S, x i < T) (hy : ∀ i ∈ S, (x + v) i < T) :
    Real.log (cut T S f (x + v)) - Real.log (cut T S f x) ≤
      -pairJ T S f x v / cut T S f x := by
  have hx0 := cut_pos T S hf hp x hx
  have hd := (along T S hf x v hv).log (by simpa using hx0.ne')
  simp only [zero_smul, add_zero] at hd
  suffices Real.log (cut T S f (x + (1 : ℝ) • v)) - Real.log (cut T S f (x + (0 : ℝ) • v)) ≤
      -pairJ T S f x v / cut T S f x by simpa
  apply chord hd
  intro s hs
  have hy' (i : Fin n) (hi : i ∈ S) : (x + s • v) i < T := by
    have hyi := hy i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hyi ⊢
    rcases le_total 0 (v i) with h|h
    · exact lt_of_le_of_lt (add_le_add_right (mul_le_of_le_one_left h hs.2) _) hyi
    · exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.1 h)) (hx i hi)
  have hy0 := cut_pos T S hf hp _ hy'
  have h := Real.log_le_log (Real.sqrt_pos.mpr (mul_pos hx0 hy0))
    (cut_mid T S hf hp hm x _ hx hy')
  rw [Real.log_sqrt (mul_pos hx0 hy0).le, Real.log_mul hx0.ne' hy0.ne'] at h
  have he : (2 : ℝ)⁻¹ • (x + (x + s • v)) = x + (s / 2) • v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [zero_smul, add_zero, he] using h

/-- The negative logarithmic gradient is monotone, tested on a segment of
positive length t in direction v. -/
private theorem gradient_mono (hf : Continuous f) (hp : ∀ x, 0 < f x) (hm : MPL f)
    (x y v : Vec n) (hv : ∀ i ∉ S, v i = 0) {t : ℝ} (ht : 0 < t)
    (he : y - x = t • v) (hx : ∀ i ∈ S, x i < T) (hy : ∀ i ∈ S, y i < T) :
    pairJ T S f x v / cut T S f x ≤ pairJ T S f y v / cut T S f y := by
  have hx' : x + t • v = y := by rw [← he]; abel
  have hy' : y + (-t) • v = x := by rw [neg_smul, ← he]; abel
  have ha := tangent hf hp hm x (t • v) (S := S)
    (fun i hi => by simp [hv i hi]) hx (hx' ▸ hy)
  have hb := tangent hf hp hm y ((-t) • v) (S := S)
    (fun i hi => by simp [hv i hi]) hy (hy' ▸ hx)
  have scale (z : Vec n) (c : ℝ) : pairJ T S f z (c • v) = c * pairJ T S f z v := by
    simp only [pairJ, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  rw [hx', scale, neg_div, mul_div_assoc] at ha
  rw [hy', scale, neg_mul, neg_neg, mul_div_assoc] at hb
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [ha, hb]

/-- The pairing vᵀMu with diagonal B and off-diagonal codimension-two masses. -/
private def crossM (T : ℝ) (S : Finset (Fin n)) (f : Vec n → ℝ) (v u : Vec n) : ℝ :=
  ∑ i ∈ S, v i * ((∑ j ∈ S.erase i, u j * cut T ((S.erase i).erase j) f 0) + u i * B T S f i)

/-- The inward derivative of the negative logarithmic gradient, paired with v. -/
private theorem gradient_deriv (hf : Continuous f) (hs : slopeOK T S f)
    (hp0 : 0 < cut T S f 0) (v u : Vec n)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i ∉ S, u i = 0) :
    HasDerivWithinAt (fun t : ℝ => pairJ T S f (t • u) v / cut T S f (t • u))
      ((pairJ T S f 0 v * pairJ T S f 0 u - crossM T S f v u * cut T S f 0) /
        (cut T S f 0)^2) (Set.Ici 0) 0 := by
  have hJ : HasDerivWithinAt (fun t : ℝ => pairJ T S f (t • u) v)
      (-crossM T S f v u) (Set.Ici 0) 0 := by
    simp only [pairJ, crossM, ← sum_neg_distrib]
    apply HasDerivWithinAt.fun_sum
    intro i hi
    apply ((facet T S hf hs u hu hv i hi).const_mul (v i)).congr_deriv
    ring
  have hF : HasDerivAt (fun t : ℝ => cut T S f (t • u)) (-pairJ T S f 0 u) 0 := by
    simpa only [zero_add, pairJ] using along T S hf 0 u hv
  apply (hJ.fun_div hF.hasDerivWithinAt (by simpa using hp0.ne')).congr_deriv
  rw [zero_smul]
  ring

/-- A one-sided derivative at a minimum is nonnegative. -/
private theorem inward_nonneg {g : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt g d (Set.Ici 0) 0) (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 ≤ g t) :
    0 ≤ d := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} := fun _ ht =>
    ⟨(Set.mem_Ioi.mp ht).le, (Set.mem_Ioi.mp ht).ne'⟩
  apply ge_of_tendsto (h.mono_left (nhdsWithin_mono _ hsub))
  filter_upwards [hg, self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr ht) (Set.mem_Ioi.mp ht').le


/-- Proposition 3 for the active variables. The inward derivatives need only be
taken at nonnegative vectors. We compare the gradient along the two rays
generated by the positive and negative parts of an arbitrary direction. -/
theorem word_bound {T : ℝ} (ht : 0 < T) (S : Finset (Fin n)) {f : Vec n → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) (hm : MPL f) (hs : slopeOK T S f)
    (u : Vec n) :
    (∑ i ∈ S, B T S f i * (u i)^2) +
      (∑ i ∈ S, ∑ j ∈ S.erase i, cut T ((S.erase i).erase j) f 0 * u i * u j) ≤
    (∑ i ∈ S, cut T (S.erase i) f 0 * u i)^2 / cut T S f 0 := by
  let p : Vec n := fun i => if i ∈ S then max (u i) 0 else 0
  let m : Vec n := fun i => if i ∈ S then max (-u i) 0 else 0
  let v : Vec n := p - m
  have hp' (i : Fin n) : 0 ≤ p i := by by_cases hi : i ∈ S <;> simp [p, hi]
  have hm' (i : Fin n) : 0 ≤ m i := by by_cases hi : i ∈ S <;> simp [m, hi]
  have vp : ∀ i ∉ S, p i = 0 := fun i hi => ite_eq_right hi
  have vm : ∀ i ∉ S, m i = 0 := fun i hi => ite_eq_right hi
  have vv : ∀ i ∉ S, v i = 0 := fun i hi => by simp [v, vp i hi, vm i hi]
  have vu (i : Fin n) (hi : i ∈ S) : v i = u i := by
    simp only [v, p, m, Pi.sub_apply, ite_eq_left hi]
    rcases le_total 0 (u i) with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have h0 := cut_pos T S hf hp 0 (fun _ _ => ht)
  have htiny (a : Vec n) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, (t • a) i < T := by
    refine eventually_all.mpr fun i => ?_
    apply Eventually.filter_mono nhdsWithin_le_nhds
    apply ContinuousAt.eventually_lt (f := fun t : ℝ => (t • a) i) (g := fun _ => T)
      (by fun_prop) continuousAt_const
    simpa
  have h := inward_nonneg ((gradient_deriv hf hs h0 v p hp' vp).fun_sub
    (gradient_deriv hf hs h0 v m hm' vm)) (by
      filter_upwards [htiny p, htiny m, self_mem_nhdsWithin] with t htp htm hpos
      simp only [zero_smul, sub_self, sub_nonneg]
      exact gradient_mono hf hp hm (t • m) (t • p) v vv (Set.mem_Ioi.mp hpos)
        (smul_sub t p m).symm (fun i _ => htm i) (fun i _ => htp i))
  rw [← sub_div] at h
  have hclear := (le_div_iff₀ (sq_pos_of_pos h0)).mp h
  rw [zero_mul] at hclear
  have hJ : pairJ T S f 0 p - pairJ T S f 0 m = pairJ T S f 0 v := by
    simp only [pairJ, v, Pi.sub_apply, sub_mul, sum_sub_distrib]
  have hM : crossM T S f v p - crossM T S f v m = crossM T S f v v := by
    simp only [crossM, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub, add_sub_add_comm, ← sum_sub_distrib, ← sub_mul]
    simp only [v, Pi.sub_apply, sub_mul]
  have hbound : crossM T S f v v ≤ (pairJ T S f 0 v)^2 / cut T S f 0 := by
    apply (le_div_iff₀ h0).mpr
    rw [← hM, sq]
    nth_rw 2 [← hJ]
    linarith only [hclear]
  have hA : pairJ T S f 0 v = ∑ i ∈ S, cut T (S.erase i) f 0 * u i :=
    sum_congr rfl fun i hi => by rw [vu i hi, mul_comm]
  rw [hA] at hbound
  refine le_trans (le_of_eq ?_) hbound
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [vu i hi, mul_add, mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [vu j (mem_of_mem_erase hj)]
    ring
  · ring

end Bang
end

end

/-! ## 17. The array of words -/

section

/-! Line sums on the array of partially selected sides. -/

noncomputable section
namespace Bang.Lines
open Bang.Basic Finset Function

variable {n : ℕ}

/-- The sum of the three entries on the coordinate line. -/
def D (g : X n → ℝ) (i : Fin n) (x : X n) :=
  ∑ s : Option Bool, g (update x i s)

/-- The weighted sum of the line sums. -/
def L (w g : X n → ℝ) (x : X n) :=
  ∑ i, w (parent x i) * D g i x

/-- Local inequality with one variable for every coordinate. -/
def UniformLocal (w : X n → ℝ) (B : X n → Fin n → ℝ) : Prop :=
  ∀ (x : X n) (v : Fin n → ℝ),
    (∑ i, B x i * (v i)^2) + (∑ i, ∑ j, if i ≠ j then
      w (parent (parent x i) j) * v i * v j else 0) ≤
      (∑ i, w (parent x i) * v i)^2 / w x

/-- The three diagonal coefficients on each line sum to a nonnegative
number, with a stronger bound for each line through the origin. -/
def UniformSum (p : Fin n → ℝ) (B : X n → Fin n → ℝ) : Prop :=
  ∀ (E : X n) (i : Fin n), E i = none →
    (if E = root then (p i)⁻¹ else 0) ≤ ∑ s : Option Bool, B (update E i s) i

theorem sum_coord (i : Fin n) (f : X n → ℝ) :
    (∑ x, f x) = ∑ x ∈ univ.filter (fun y : X n => y i = none),
        ∑ s : Option Bool, f (update x i s) := by
  let e : ({x : X n // x i = none} × Option Bool) ≃ X n :=
    { toFun := fun y => update y.1.val i y.2
      invFun := fun x => (⟨parent x i, by simp [parent]⟩, x i)
      left_inv := by
        rintro ⟨⟨x,hx⟩,b⟩
        refine Prod.ext (Subtype.ext ?_) ?_
        · change update (update x i b) i none = x
          rw [update_idem, ← hx, update_eq_self]
        · exact update_self i b x
      right_inv := by
        intro x
        change update (update x i none) i (x i) = x
        rw [update_idem, update_eq_self] }
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rw [Finset.sum_subtype _ (p := fun x : X n => x i = none) (by simp)]
  rfl

end Bang.Lines
end

end

/-! ## 18. Adjoining zero letters -/

section

/-! Restoring an unused coordinate amounts to adjoining an independent
exponential variable of rate one. It contributes zero to the defect in
the local inequality. -/
noncomputable section
namespace Bang.Lines
open Bang.Basic Finset Function
variable {n : ℕ}

def extend (w : X n → ℝ) (b : X n → Fin n → ℝ) (x : X n) (i : Fin n) : ℝ :=
  if x i = none then w x else b x i

theorem extend_sum {p : Fin n → ℝ} {w : X n → ℝ} {b : X n → Fin n → ℝ}
    (h : SumBound p w b) : UniformSum p (extend w b) := by
  intro x i hi
  have h0 : update x i none = x := by rw [← hi, update_eq_self]
  rw [Fintype.sum_option, h0]
  simpa only [extend, hi, ↓reduceIte, update_self, reduceCtorEq, child] using h x i hi

private lemma expand (d a : Fin n → ℝ) (q : Fin n → Fin n → ℝ) (W : ℝ) :
    (∑ i, d i) + (∑ i, ∑ j, q i j) - (∑ i, a i)^2 / W =
      ∑ i, ∑ j, ((if i = j then d i else 0) + q i j - a i * a j / W) := by
  simp only [sq, sum_mul, mul_sum, sum_div, sum_sub_distrib, sum_add_distrib]
  simp
  rw [sum_comm]

theorem extend_local {w : X n → ℝ} {b : X n → Fin n → ℝ}
    (hw : ∀ x, 0 < w x) (h : LocalBound w b) :
    UniformLocal w (extend w b) := by
  intro x v
  have h' := sub_nonpos.mpr (h x v)
  apply sub_nonpos.mp
  rw [expand]
  rw [expand] at h'
  refine le_trans (le_of_eq ?_) h'
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hw' := hw x
  by_cases hi : x i = none
  · have ei : parent x i = x := by rw [parent, ← hi, update_eq_self]
    by_cases hij : i = j
    · subst j
      simp [extend, hi, ei]
      field_simp
      ring
    · simp [hij, hi, ei]
      field_simp
      ring
  · by_cases hj : x j = none
    · have ej : parent x j = x := by rw [parent, ← hj, update_eq_self]
      have hij : i ≠ j := fun he => hi (he ▸ hj)
      have eij : parent (parent x i) j = parent x i := by
        have hji : parent x i j = none := by simp [parent, hij.symm, hj]
        rw [parent, ← hji, update_eq_self]
      simp [hij, hj, ej, eij]
      field_simp
      ring
    · simp [extend, hi, hj]

end Bang.Lines
end

end

/-! ## 19. The one-word and line inequalities -/

section

/-!
## Word integrals, facets and the estimates of Section 5

A word is a function to Option Bool. A zero is represented by none.
The integral for its zero letters was evaluated in (H3). The lower-dimensional
integrals below use precisely the remaining coordinates, called sites.
-/
noncomputable section
namespace Bang
open Bang.Basic Finset Function
variable {n : ℕ}

def sites (F : X n) := univ.filter (fun i => F i ≠ none)
def fill (F : X n) (i : Fin n) := (F i).getD false

@[simp] theorem mem_sites (F : X n) (i : Fin n) : i ∈ sites F ↔ F i ≠ none := by
  simp [sites]
@[simp] theorem sites_root : sites (root : X n) = ∅ := by ext; simp [root, sites]
@[simp] theorem sites_full (ω : Fin n → Bool) : sites (full ω) = univ := by
  ext
  simp [full, sites]
@[simp] theorem fill_full (ω : Fin n → Bool) : fill (full ω) = ω := by
  funext i
  simp [fill, full]

theorem sites_parent (F : X n) (i : Fin n) :
    sites (parent F i) = (sites F).erase i := by
  ext j
  by_cases hj : j = i
  · simp [hj, parent]
  · simp [hj, parent]

theorem sites_child (F : X n) (i : Fin n) (s : Bool) :
    sites (child F i s) = insert i (sites F) := by
  ext j
  by_cases hj : j = i
  · simp [hj, child]
  · simp [hj, child]

theorem fill_parent (F : X n) (i : Fin n) :
    fill (parent F i) = Function.update (fill F) i false := by
  funext j
  by_cases hj : j = i
  · simp [hj, parent, fill]
  · simp [hj, parent, fill]

theorem fill_child (F : X n) (i : Fin n) (s : Bool) :
    fill (child F i s) = Function.update (fill F) i s := by
  funext j
  by_cases hj : j = i
  · simp [hj, child, fill]
  · simp [hj, child, fill]

private theorem sum_two (F : X n) (g : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, if F i ≠ none ∧ F j ≠ none ∧ i ≠ j then g i j else 0) =
      ∑ i ∈ sites F, ∑ j ∈ (sites F).erase i, g i j := by
  conv_rhs => arg 2; ext i; rw [← filter_ne', sum_filter, sites, sum_filter]
  rw [sites, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : F i ≠ none
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : F j ≠ none <;> simp [hi, hj, ne_comm]
  · simp [hi]

variable {Z : Type} (Y : Fin n → Bool → Z → ℝ)

/-- W in Section 4. -/
def W (T : ℝ) (F : X n) : ℝ := cut T (sites F) (dens Y (fill F)) 0

/-- The facet integral of the density times the inward derivative of H.
Only signed coordinates are needed here. Bang.Lines.extend puts back Bᵢ = W
for the zero letters. -/
def diagonal (T : ℝ) (F : X n) (i : Fin n) : ℝ :=
  -cut T ((sites F).erase i) (change Y (fill F) i) 0

@[simp] theorem W_root [Nonempty Z] (T : ℝ) : W Y T root = 1 := by
  simp [W]

theorem W_full (T : ℝ) (ω : Fin n → Bool) :
    W Y T (full ω) = cut T univ (dens Y ω) 0 := by
  simp [W]

variable [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (hc : ∀ i s, Continuous (Y i s)) {T : ℝ}
include hc

theorem W_pos (ht : 0 < T) (F : X n) : 0 < W Y T F :=
  cut_pos T _ (dens_cont Y hc _) (dens_pos Y _) 0 (fun _ _ => ht)

private theorem W_at (T : ℝ) (F : X n) (i : Fin n)
    (s : Bool) (S : Finset (Fin n)) (hi : i ∉ S) :
    cut T S (dens Y (update (fill F) i s)) 0 =
    cut T S (dens Y (fill F)) 0 := by
  refine cut_congr T S (dens_cont Y hc _) (dens_cont Y hc _) 0 ?_
  intro y _ hy
  exact dens_change Y _ y i s (hy i hi)

/-- Proposition 4(a), codimension one. -/
theorem W_parent (T : ℝ) (F : X n) (i : Fin n) :
    W Y T (parent F i) = cut T ((sites F).erase i) (dens Y (fill F)) 0 := by
  rw [W, sites_parent, fill_parent, W_at Y hc T F i false _ (notMem_erase _ _)]

/-- Proposition 4(a), codimension two. -/
theorem W_parents (T : ℝ) (F : X n) (i j : Fin n) :
    W Y T (parent (parent F i) j) =
      cut T (((sites F).erase i).erase j) (dens Y (fill F)) 0 := by
  rw [W_parent Y hc, sites_parent, fill_parent]
  exact W_at Y hc T F i false _ (by simp)

/-- Lemma 7(b), the part from changing the density on a fixed facet. -/
theorem diagonal_deriv (ht : 0 < T) (F : X n) (i : Fin n) :
    HasDerivWithinAt
      (fun r : ℝ => cut T ((sites F).erase i) (dens Y (fill F)) (r • Pi.single i 1))
      (-diagonal Y T F i) (Set.Ici 0) 0 := by
  rw [diagonal, neg_neg]
  exact normal_integral ht _ i (notMem_erase _ _) (dens_cont Y hc _)
      (change_has Y hc _ i) (dens_bound Y hc _ (dens_cont Y hc _) T i)

/-- Identify the analytic coefficient used by the gradient argument
with the integral defined on page 5. -/
theorem diagonal_eq (ht : 0 < T) (F : X n) (i : Fin n) :
    diagonal Y T F i = B T (sites F) (dens Y (fill F)) i := by
  rw [B, (diagonal_deriv Y hc ht F i).derivWithin (uniqueDiffWithinAt_Ici _), neg_neg]

/-- Proposition 3 restricted to the signed letters. -/
theorem signed_local (ht : 0 < T) : LocalBound (W Y T) (diagonal Y T) := by
  intro F u
  rw [sum_two F (fun i j => W Y T (parent (parent F i) j) * u i * u j)]
  rw [← sum_filter, ← sum_filter]
  change (∑ i ∈ sites F, diagonal Y T F i * u i ^ 2) +
    (∑ i ∈ sites F, ∑ j ∈ (sites F).erase i, W Y T
      (parent (parent F i) j) * u i * u j) ≤
    (∑ i ∈ sites F, W Y T (parent F i) * u i)^2 / W Y T F
  simp_rw [W_parents Y hc T, W_parent Y hc T, diagonal_eq Y hc ht]
  refine word_bound ht _ (dens_cont Y hc _) (dens_pos Y _) (dens_mid Y hc _) ?_ u
  intro i _
  rw [← diagonal_eq Y hc ht F]
  exact diagonal_deriv Y hc ht F i

/-- Proposition 3, now with every coordinate present. -/
theorem proposition3 (ht : 0 < T) :
    Bang.Lines.UniformLocal (W Y T) (Bang.Lines.extend (W Y T) (diagonal Y T)) :=
  Bang.Lines.extend_local (W_pos Y hc ht) (signed_local Y hc ht)

/-- Proposition 4(b). The inward normal derivatives along a line have
a common maximizer on the facet. Integrate their pointwise inequality. -/
theorem line_nonneg (ht : 0 < T) (hy : ∀ i z, Y i false z + Y i true z = -1)
    (E : X n) (i : Fin n) (hi : E i = none) :
    0 ≤ W Y T E + ∑ s, diagonal Y T (child E i s) i := by
  have hm : i ∉ sites E := by simp [hi]
  let ω (s : Bool) := update (fill E) i s
  have h := normal_add_le ht (sites E) i
    (dens_cont Y hc (ω true)) (dens_cont Y hc (ω false)) (dens_cont Y hc (fill E))
    (change_has Y hc _ i) (change_has Y hc _ i)
    (dens_bound Y hc _ (dens_cont Y hc _) T i) (dens_bound Y hc _ (dens_cont Y hc _) T i)
    (fun x _ hx => line_point Y hc hy (fill E) i x (hx i hm))
  rw [Fintype.sum_bool]
  simp only [diagonal, sites_child, fill_child, erase_insert hm, W]
  dsimp only [ω] at h
  linarith only [h]

/-- Proposition 4(c), an exact equality at every axis. -/
theorem axis_sum (T : ℝ) (p : Fin n → ℝ)
    (hp : ∀ i, (⨆ z, Y i false z) + (⨆ z, Y i true z) = (p i)⁻¹ - 1)
    (i : Fin n) :
    W Y T root + ∑ s, diagonal Y T (child root i s) i = (p i)⁻¹ := by
  simp only [W_root, Fintype.sum_bool, diagonal, sites_child, sites_root, insert_empty_eq,
    erase_singleton, cut_empty, change, dens_origin, inward_origin Y hc, fill_child,
    update_self, one_mul, neg_neg]
  linarith only [hp i]

theorem line_bound (ht : 0 < T) (p : Fin n → ℝ)
    (hy : ∀ i z, Y i false z + Y i true z = -1)
    (hp : ∀ i, (⨆ z, Y i false z) + (⨆ z, Y i true z) = (p i)⁻¹ - 1) :
    SumBound p (W Y T) (diagonal Y T) := by
  intro E i hi
  by_cases h : E = root
  · subst E
    rw [ite_eq_left rfl, axis_sum Y hc T p hp]
  · rw [ite_eq_right h]
    exact line_nonneg Y hc ht hy E i hi

end Bang
end

end

/-! ## 20. The sum over all words -/

section

/-! Summing the face inequalities over all words. Two line sums on a
coordinate plane give the square of the sum of the nine entries. -/

noncomputable section
namespace Bang.Lines
open Bang.Basic Finset Function

variable {n : ℕ}

private lemma diagonal {p : Fin n → ℝ} {B : X n → Fin n → ℝ} (hs : UniformSum p B)
    (g : X n → ℝ) (i : Fin n) :
    (p i)⁻¹ * (D g i root)^2 ≤ ∑ x, B x i * (D g i x)^2 := by
  rw [sum_coord i]
  calc
    _ = ∑ E ∈ univ.filter (fun E : X n => E i = none),
        (if E = root then (p i)⁻¹ else 0) * (D g i E)^2 := by
      simp [ite_mul, root]
    _ ≤ _ := by
      refine sum_le_sum fun E hE => ?_
      have h := mul_le_mul_of_nonneg_right (hs E i (mem_filter.mp hE).2) (sq_nonneg (D g i E))
      simpa only [D, update_idem, sum_mul] using h

private lemma mixed {w : X n → ℝ} (hw : ∀ x, 0 < w x)
    (g : X n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    0 ≤ ∑ x, w (parent (parent x i) j) * D g i x * D g j x := by
  rw [sum_coord i, sum_filter, sum_coord j]
  refine sum_nonneg fun E _ => ?_
  by_cases hi : E i = none
  · have hcomm : (∑ t : Option Bool, D g i (update E j t)) =
        ∑ s : Option Bool, D g j (update E i s) := by
      simp only [D, update_comm hij]
      exact sum_comm
    simp only [update_of_ne hij, hi, ite_true]
    have hweight (s t : Option Bool) :
        parent (parent (update (update E j t) i s) i) j = parent (parent E i) j := by
      simp only [parent, update_idem, update_comm hij.symm]
    have hrow (s t : Option Bool) :
        D g j (update (update E j t) i s) = D g j (update E i s) := by
      simp only [D, update_comm hij, update_idem]
    have hcol (s t : Option Bool) :
        D g i (update (update E j t) i s) = D g i (update E j t) := by
      simp only [D, update_idem]
    simp only [hweight, hrow, hcol, ← mul_sum, ← sum_mul]
    rw [hcomm, mul_assoc]
    exact mul_nonneg (hw _).le (mul_self_nonneg _)
  · simp [update_of_ne hij, hi]

theorem estimate {n : ℕ} (p : Fin n → ℝ) (w : X n → ℝ) (B : X n → Fin n → ℝ)
    (hw : ∀ x, 0 < w x) (hl : UniformLocal w B) (hs : UniformSum p B) (g : X n → ℝ) :
    (∑ i, (p i)⁻¹ * (D g i root)^2) ≤ ∑ x, (L w g x)^2 / w x := by
  calc
    _ ≤ ∑ x, ((∑ i, B x i * (D g i x)^2) + ∑ i, ∑ j, if i ≠ j then
        w (parent (parent x i) j) * D g i x * D g j x else 0) := by
      rw [sum_add_distrib, sum_comm (f := fun x i => B x i * (D g i x)^2)]
      refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => diagonal hs g i) ?_
      rw [sum_comm]
      refine sum_nonneg fun i _ => ?_
      rw [sum_comm]
      refine sum_nonneg fun j _ => ?_
      by_cases h : i ≠ j
      · simpa only [ite_eq_left h] using mixed hw g h
      · simp only [ite_eq_right h, sum_const_zero, le_refl]
    _ ≤ _ := sum_le_sum fun x _ => hl x (fun i => D g i x)

end Bang.Lines
end

end

/-! ## 21. Solving the equation for the array -/

section

/-! Solving the line-sum system. The range is tested against linear functionals
that vanish on it, written in coordinates as arrays. -/

noncomputable section
namespace Bang.Lines
open Bang.Basic Finset Function
variable {n : ℕ}

/-- Group the ordinary scalar product by lines. -/
private lemma pairing (w f g : X n → ℝ) :
    (∑ x, f x * L w g x) =
      ∑ i, ∑ x ∈ univ.filter (fun x : X n => x i = none),
        w x * (D f i x * D g i x) := by
  simp_rw [L, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_coord i]
  refine sum_congr rfl fun x hx => ?_
  have he : update x i none = x := by rw [← (mem_filter.mp hx).2, update_eq_self]
  simp only [parent, D, update_idem, he, ← sum_mul]
  ring

/-- Every array annihilating the range has zero sum on each coordinate line. -/
private lemma zero_lines (w : X n → ℝ) (hw : ∀ x, 0 < w x)
    (f : X n → ℝ) (hf : (∑ x, f x * L w f x) = 0) :
    ∀ i x, D f i x = 0 := by
  rw [pairing] at hf
  intro i x
  have hnn (j : Fin n) (y : X n) : 0 ≤ w y * (D f j y * D f j y) :=
    mul_nonneg (hw y).le (mul_self_nonneg _)
  have hi := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (univ : Finset (Fin n))) =>
    sum_nonneg (s := univ.filter (fun y : X n => y j = none)) fun y _ =>
      hnn j y)).mp hf i (mem_univ i)
  have h0 := (sum_eq_zero_iff_of_nonneg (s := univ.filter (fun y : X n => y i = none))
    (fun y _ => hnn i y)).mp hi (parent x i) (by simp [parent])
  have hprod := (mul_eq_zero.mp h0).resolve_left (hw _).ne'
  simpa only [D, parent, update_idem] using (mul_eq_zero.mp hprod).elim id id

/-- A zero line sum replaces the middle entry by the negative sum of the other two. -/
private lemma full_sum (f : X n → ℝ) (hf : ∀ i x, D f i x = 0) :
    f root = (-1 : ℝ)^n * ∑ ω, f (full ω) := by
  induction n with
  | zero =>
    rw [Fintype.sum_subsingleton _ (fun _ => false), pow_zero, one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    let branch (s : Bool) (x : X n) : X (n+1) := Fin.cons (some s) x
    let g (s : Bool) (x : X n) := f (branch s x)
    have hg (s : Bool) (i : Fin n) (x : X n) : D (g s) i x = 0 := by
      simpa only [D, g, branch, Fin.cons_update] using hf i.succ (branch s x)
    have h0 : f root = -∑ s, g s root := by
      have h := hf 0 root
      have hu : update (root : X (n+1)) 0 none = root := update_eq_self _ _
      rw [D, Fintype.sum_option, hu] at h
      rw [eq_neg_of_add_eq_zero_left h]
      congr 1
      refine sum_congr rfl fun s _ => congrArg f ?_
      funext i
      cases i using Fin.cases <;> simp [branch, root]
    rw [h0, ← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp
      (fun ω => f (full ω)), Fintype.sum_prod_type, pow_succ, mul_neg_one, neg_mul,
      mul_sum]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [ih (g s) (hg s)]
    congr 1
    refine sum_congr rfl fun ω _ => congrArg f ?_
    change branch s (full ω) = full (Fin.cons s ω)
    funext i
    cases i using Fin.cases <;> simp [branch, full]

private lemma in_range (w : X n → ℝ) (hw : ∀ x, 0 < w x) (h : X n → ℝ)
    (hh : ∀ f : X n → ℝ, (∀ i x, D f i x = 0) → ∑ x, f x * h x = 0) :
    ∃ g, L w g = h := by
  let A : (X n → ℝ) →ₗ[ℝ] (X n → ℝ) :=
    { toFun := L w
      map_add' := by
        intro f g
        funext x
        simp [L, D, sum_add_distrib, mul_add]
      map_smul' := by
        intro r g
        funext x
        simp only [L, D, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => mul_left_comm _ _ _ }
  change h ∈ LinearMap.range A
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let f (x : X n) := φ (Pi.single x 1)
  have rep (u : X n → ℝ) : φ u = ∑ x, f x * u x := by
    have hu : (∑ x, u x • Pi.single x (1 : ℝ)) = u := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hu]
    simp only [map_sum, map_smul, smul_eq_mul, f, mul_comm]
  have hz : φ (L w f) = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφ _ (LinearMap.mem_range_self A f)
  rw [rep] at hz ⊢
  exact hh f (zero_lines w hw f hz)

/-- The right hand side r of Lemma 6. For n positive the origin and
the complete words are disjoint. -/
def rhs (x : X n) : ℝ :=
  (if x = root then 1 else 0) - (if x ∈ univ.image full then (-1 : ℝ)^n else 0)

/-- Lemma 6. The line operator has a preimage of r. -/
theorem right_array (w : X n → ℝ) (hw : ∀ x, 0 < w x) :
    ∃ g, L w g = rhs := by
  have hinj : Injective (full (n := n)) :=
    fun _ _ h => funext fun i => Option.some.inj (congrFun h i)
  apply in_range w hw
  intro f hf
  simp only [rhs, mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true, sum_ite_mem, univ_inter]
  rw [sum_image hinj.injOn, ← sum_mul, mul_comm, full_sum f hf, sub_self]

/-- Choose a right side supported on the empty word and the complete words. -/
theorem solvable (w : X n → ℝ) (hw : ∀ x, 0 < w x) (hn : 0 < n) :
    ∃ g, L w g root = 1 ∧ (∑ x, (L w g x)^2 / w x) =
      (w root)⁻¹ + ∑ ω, (w (full ω))⁻¹ := by
  let Ω : Finset (X n) := univ.image full
  have hinj : Injective (full (n := n)) :=
    fun _ _ h => funext fun i => Option.some.inj (congrFun h i)
  have hroot : root ∉ Ω := by
    rintro h
    obtain ⟨ω, _, he⟩ := mem_image.mp h
    simpa [full, root] using congrFun he ⟨0, hn⟩
  let h (x : X n) : ℝ :=
    (if x = root then 1 else 0) - (if x ∈ Ω then (-1 : ℝ)^n else 0)
  obtain ⟨g, hg⟩ := right_array w hw
  change L w g = h at hg
  refine ⟨g, by simp [hg, h, hroot], ?_⟩
  have he (x : X n) : (h x)^2 / w x =
      (if x = root then (w root)⁻¹ else 0) + (if x ∈ Ω then (w x)⁻¹ else 0) := by
    by_cases hx : x = root
    · subst x
      simp [h, hroot]
    by_cases ho : x ∈ Ω
    · have hs : ((-1 : ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      simp [h, hx, ho, hs]
    · simp [h, hx, ho]
  simp only [hg, he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
    sum_ite_mem, univ_inter, Ω, sum_image hinj.injOn]

end Bang.Lines
end

end

/-! ## 22. Weighted Cauchy–Schwarz -/

section

/-! ## Section 6. The quantitative inequality before taking the limit in T. -/

namespace Bang
open Bang.Basic Finset Bang.Lines

/-- Equation (6.3). Apply Proposition 5 to the array from Lemma 6, then
use the weighted Cauchy–Schwarz inequality on the lines through the origin. -/
theorem finite_bound {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (w : X n → ℝ)
    (b : X n → Fin n → ℝ) (hp : ∀ i, 0 < p i) (hw : ∀ F, 0 < w F) (hr : w root = 1)
    (hl : LocalBound w b) (hs : SumBound p w b) :
    (∑ i, p i)⁻¹ ≤ 1 + ∑ ω : Fin n → Bool, (w (full ω))⁻¹ := by
  obtain ⟨g, hroot, hnorm⟩ := solvable w hw hn
  have he := estimate p w (extend w b) hw (extend_local hw hl) (extend_sum hs) g
  have hsum : ∑ i, D g i root = 1 := by
    have hparent (i : Fin n) : parent root i = root := Function.update_eq_self _ _
    simpa only [L, hparent, hr, one_mul] using hroot
  rw [hnorm, hr, inv_one] at he
  refine le_trans ?_ he
  have hcs := sq_sum_div_le_sum_sq_div univ (fun i => D g i root) (g := p) (fun i _ => hp i)
  simpa only [hsum, one_pow, div_eq_inv_mul, mul_one] using hcs

end Bang

end

/-! ## 23. The covering theorem -/

section

/-!
## Theorem 1 and the quantitative estimate (6.3)

The estimate precedes the covering assumption. It holds for any positive
cutoff T, with the original density, on an arbitrary compact index space Z.
-/

namespace Bang
open Bang.Basic Finset Filter Topology

/-- Section 6, equation (6.3). No covering assumption. -/
theorem quantitative {n : ℕ} (hn : 0 < n) {Z : Type} [TopologicalSpace Z]
    [CompactSpace Z] [Nonempty Z] (p : Fin n → ℝ) (Y : Fin n → Bool → Z → ℝ)
    (hp : ∀ i, 0 < p i) (hc : ∀ i s, Continuous (Y i s))
    (hy : ∀ i z, Y i false z + Y i true z = -1)
    (hmax : ∀ i, (⨆ z, Y i false z) + (⨆ z, Y i true z) = (p i)⁻¹ - 1)
    {T : ℝ} (ht : 0 < T) :
    (∑ i, p i)⁻¹ ≤ 1 + ∑ ω : Fin n → Bool, (cut T univ (dens Y ω) 0)⁻¹ := by
  simpa only [W_full] using finite_bound hn p (W Y T) (diagonal Y T) hp
    (W_pos Y hc ht) (W_root Y T) (signed_local Y hc ht) (line_bound Y hc ht p hy hmax)

/-- Section 6, the limit of the finite sum of the reciprocal masses. -/
theorem compact_tests : CompactTests := by
  intro n Z _ _ _ p Y hn hp hc hy hmax hsep
  have div (ω : Fin n → Bool) :
      Tendsto (fun T : ℝ => cut T univ (dens Y ω) 0) atTop atTop := by
    obtain ⟨q, hq, hne, hqY⟩ := hsep ω
    exact divergent Y hc ω (dens_cont Y hc ω) q hq hne hqY
  have lim : Tendsto (fun T : ℝ => ∑ ω : Fin n → Bool, (cut T univ (dens Y ω) 0)⁻¹)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun ω T => (cut T univ (dens Y ω) 0)⁻¹)
      (a := fun _ => (0 : ℝ)) univ
      (fun ω _ => tendsto_inv_atTop_zero.comp (div ω))
  have le : (∑ i, p i)⁻¹ ≤ 1 + (0 : ℝ) := by
    apply ge_of_tendsto (lim.const_add 1)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    exact quantitative hn p Y hp hc hy hmax ht
  have pos : 0 < ∑ i, p i :=
    sum_pos (fun i _ => hp i) ⟨⟨0, hn⟩, mem_univ _⟩
  rw [add_zero, ← one_div, div_le_iff₀ pos, one_mul] at le
  exact le

/-- Theorem 1 for nonconstant affine functionals and closed planks,
including planks of zero width. The statement is independent of the proof. -/
theorem theorem1 : AffinePlankTheorem := of_linear (plank_of_tests compact_tests)

end Bang

end

end
