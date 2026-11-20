import TraceFormulas.MeasureTheory.HaarBasics

/-!
# Appendix A.2: basic Haar measure results (partial)

These declarations apply to nonzero regular Borel left-invariant measures on
the book's locally compact Hausdorff second-countable groups. The formal facts
also hold without a Hausdorff hypothesis; inversion needs neither local
compactness nor second countability. Mathlib supplies the
standard measurable structure and measure operations; no measure is defined by
the desired conclusion. In these spaces regularity also gives compact inner
approximation on every Borel set, matching the book's Radon convention.

The companion covers the general Haar propositions and corollaries, including
the book's convention for the modular character. The affine-group density
example remains open.
-/
noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TraceFormulas.Volume01.A.Appendices.A.Section02

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [MeasurableSpace L] [BorelSpace L] [LocallyCompactSpace L]
  [SecondCountableTopology L]

theorem haar_positive_on_open (ν : Measure L) [ν.Regular]
    [IsMulLeftInvariant ν] (hν : ν ≠ 0) {U : Set L}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < ν U :=
  HaarBasics.positive_on_open ν hν hU hne

omit [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem haar_inverse (ν : Measure L) [ν.Regular]
    [IsMulLeftInvariant ν] (hν : ν ≠ 0) :
    ν.inv.Regular ∧ IsMulRightInvariant ν.inv ∧ ν.inv ≠ 0 :=
  HaarBasics.inverse_is_right_haar ν hν

omit [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem haar_inverse_of_right (ν : Measure L) [ν.Regular]
    [IsMulRightInvariant ν] (hν : ν ≠ 0) :
    ν.inv.Regular ∧ IsMulLeftInvariant ν.inv ∧ ν.inv ≠ 0 :=
  HaarBasics.inverse_is_left_haar ν hν

omit [SecondCountableTopology L] in
theorem haar_translation_continuity (μ : Measure L) [μ.Regular] {f : L → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun h : L => ∫ x, f (x * h) ∂μ) :=
  HaarBasics.continuous_integral_right_translate μ hf hc

theorem haar_unique_scale (ν μ : Measure L) [ν.Regular] [μ.Regular]
    [IsMulLeftInvariant ν] [IsMulLeftInvariant μ] (hν : ν ≠ 0) (hμ : μ ≠ 0) :
    ∃! c : ℝ≥0, 0 < c ∧ ν = (c : ℝ≥0∞) • μ := by
  letI := HaarBasics.left_haar_of_nonzero ν hν
  letI := HaarBasics.left_haar_of_nonzero μ hμ
  exact HaarBasics.unique_positive_scale ν μ

theorem haar_right_unique_scale (ν μ : Measure L) [ν.Regular] [μ.Regular]
    [IsMulRightInvariant ν] [IsMulRightInvariant μ] (hν : ν ≠ 0) (hμ : μ ≠ 0) :
    ∃! c : ℝ≥0, 0 < c ∧ ν = (c : ℝ≥0∞) • μ :=
  HaarBasics.right_unique_positive_scale ν μ hν hμ

theorem haar_right_translate_scale (ν : Measure L) [ν.Regular]
    [IsMulLeftInvariant ν] (hν : ν ≠ 0) (h : L) :
    ∃! c : ℝ≥0, 0 < c ∧ map (fun x => x * h⁻¹) ν = (c : ℝ≥0∞) • ν := by
  letI := HaarBasics.left_haar_of_nonzero ν hν
  exact HaarBasics.right_translate_scale ν h

omit [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem haar_right_translate_apply (ν : Measure L) (h : L) {E : Set L}
    (hE : MeasurableSet E) :
    map (fun x => x * h⁻¹) ν E = ν ((fun x => x * h) '' E) :=
  HaarBasics.right_translate_apply ν h hE

theorem haar_modular_function (ν : Measure L) [ν.Regular] [IsMulLeftInvariant ν] (hν : ν ≠ 0) :
    ∃! Δ : L →* ℝ≥0, Continuous Δ ∧ (∀ h, 0 < Δ h) ∧
      ∀ h, map (· * h⁻¹) ν = (Δ h : ℝ≥0∞) • ν := by
  letI := HaarBasics.left_haar_of_nonzero ν hν
  exact HaarBasics.right_set_character_unique ν

theorem haar_modular_set (ν : Measure L) [ν.Regular] [IsMulLeftInvariant ν]
    (hν : ν ≠ 0) (h : L) {E : Set L} (hE : MeasurableSet E) :
    ν ((fun x => x * h) '' E) = (HaarBasics.rightSetCharacter h : ℝ≥0∞) * ν E := by
  letI := HaarBasics.left_haar_of_nonzero ν hν
  rw [← HaarBasics.right_translate_apply ν h hE, map_right_mul_eq_modularCharacterFun_smul,
    smul_apply]
  rfl

theorem haar_modular_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure L) [ν.Regular] [IsMulLeftInvariant ν] (hν : ν ≠ 0) (f : L → F) (h : L) :
    (∫ x, f (x * h) ∂ν) = (HaarBasics.rightSetCharacter h)⁻¹ • ∫ x, f x ∂ν := by
  letI := HaarBasics.left_haar_of_nonzero ν hν
  rw [HaarBasics.integral_right_translate, HaarBasics.modularCharacterFun_eq_inv_rightSetCharacter]

theorem haar_modular_lintegral (ν : Measure L) [ν.Regular] [IsMulLeftInvariant ν]
    (hν : ν ≠ 0) (f : L → ℝ≥0∞) (h : L) :
    (∫⁻ x, f (x * h) ∂ν) = (HaarBasics.rightSetCharacter h)⁻¹ • ∫⁻ x, f x ∂ν := by
  letI := HaarBasics.left_haar_of_nonzero ν hν
  rw [HaarBasics.lintegral_right_translate, HaarBasics.modularCharacterFun_eq_inv_rightSetCharacter]

theorem haar_unimodular (ν : Measure L) [ν.Regular] [IsMulLeftInvariant ν] (hν : ν ≠ 0) :
    IsMulRightInvariant ν ↔ ∀ h : L, HaarBasics.rightSetCharacter h = 1 := by
  letI := HaarBasics.left_haar_of_nonzero ν hν
  exact HaarBasics.right_invariant_iff_modularCharacter ν

theorem haar_right_invariant_of_one (ν μ : Measure L) [ν.Regular] [μ.Regular]
    [IsMulLeftInvariant ν] [IsMulLeftInvariant μ] (hν : ν ≠ 0) (hμ : μ ≠ 0)
    [IsMulRightInvariant ν] : IsMulRightInvariant μ :=
  (haar_unimodular μ hμ).2 ((haar_unimodular ν hν).1 inferInstance)

theorem haar_compact_normalization [CompactSpace L] (ν : Measure L) [ν.Regular]
    [IsMulLeftInvariant ν] (hν : ν ≠ 0) :
    let μ := (ν univ)⁻¹ • ν
    IsProbabilityMeasure μ ∧ IsHaarMeasure μ ∧ IsMulRightInvariant μ ∧
      ∀ η : Measure L, IsProbabilityMeasure η → IsHaarMeasure η → η = μ := by
  letI := HaarBasics.left_haar_of_nonzero ν hν
  exact HaarBasics.compact_normalized_haar ν

theorem haar_abelian {A : Type*} [CommGroup A] [MeasurableSpace A] (ν : Measure A)
    [IsMulLeftInvariant ν] : IsMulRightInvariant ν :=
  MeasureTheory.IsMulLeftInvariant.isMulRightInvariant

end TraceFormulas.Volume01.A.Appendices.A.Section02
