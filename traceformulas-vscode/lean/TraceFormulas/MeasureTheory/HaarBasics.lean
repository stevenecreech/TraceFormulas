import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Haar measure: nonvanishing, uniqueness, and left/right transport

These results use actual Borel measures and the standard topological group
structure. In second-countable locally compact Hausdorff groups, Mathlib's
`Regular` and finite-on-compacts hypotheses also supply inner regularity on all
Borel sets. The book's nonzero regular left-invariant measure therefore gives
Mathlib's `IsHaarMeasure`, whose fields include positivity on nonempty open sets.

The uniqueness proof reuses Mathlib's general uniqueness of sigma-finite
invariant measures. Its normalization uses a compact set with nonempty interior.
For right translation, `map (fun x => x * h⁻¹) ν` evaluates on a Borel set `E`
as `ν (E * h)`: the inverse is essential to the manuscript's scalar convention.
-/
noncomputable section

open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace TraceFormulas.HaarBasics

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [MeasurableSpace L] [BorelSpace L] [LocallyCompactSpace L]
  [SecondCountableTopology L]

theorem left_haar_of_nonzero (ν : Measure L) [ν.Regular]
    [IsMulLeftInvariant ν] (hν : ν ≠ 0) : IsHaarMeasure ν := by
  letI : NeZero ν := ⟨hν⟩
  exact { toIsFiniteMeasureOnCompacts := inferInstance
          toIsMulLeftInvariant := inferInstance
          toIsOpenPosMeasure := inferInstance }

theorem positive_on_open (ν : Measure L) [ν.Regular]
    [IsMulLeftInvariant ν] (hν : ν ≠ 0) {U : Set L}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < ν U := by
  letI := left_haar_of_nonzero ν hν
  exact hU.measure_pos ν hne

omit [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem inverse_is_right_haar (ν : Measure L) [ν.Regular]
    [IsMulLeftInvariant ν] (hν : ν ≠ 0) :
    ν.inv.Regular ∧ IsMulRightInvariant ν.inv ∧ ν.inv ≠ 0 := by
  refine ⟨regular_inv_iff.mpr inferInstance, inferInstance, ?_⟩
  intro hz
  apply hν
  have h := congrArg Measure.inv hz
  rw [Measure.inv_inv] at h
  simpa only [Measure.inv_def, Measure.map_zero] using h

omit [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem inverse_is_left_haar (ν : Measure L) [ν.Regular]
    [IsMulRightInvariant ν] (hν : ν ≠ 0) :
    ν.inv.Regular ∧ IsMulLeftInvariant ν.inv ∧ ν.inv ≠ 0 := by
  refine ⟨regular_inv_iff.mpr inferInstance, inferInstance, ?_⟩
  intro hz
  apply hν
  have h := congrArg Measure.inv hz
  rw [Measure.inv_inv] at h
  simpa only [Measure.inv_def, Measure.map_zero] using h

theorem unique_positive_scale (ν μ : Measure L)
    [IsHaarMeasure ν] [IsHaarMeasure μ] :
    ∃! c : ℝ≥0, 0 < c ∧ ν = (c : ℝ≥0∞) • μ := by
  let K : PositiveCompacts L := Classical.choice inferInstance
  have hμ0 : μ K ≠ 0 := (measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have hν0 : ν K ≠ 0 := (measure_pos_of_nonempty_interior ν K.interior_nonempty).ne'
  have hμfin : μ K ≠ ⊤ := K.isCompact.measure_ne_top
  have hνfin : ν K ≠ ⊤ := K.isCompact.measure_ne_top
  have heq : ν = (ν K / μ K) • μ := measure_eq_div_smul ν μ hμ0 hμfin
  have hfin : ν K / μ K ≠ ⊤ := ENNReal.div_ne_top hνfin hμ0
  have hpos : 0 < ν K / μ K := ENNReal.div_pos hν0 hμfin
  refine ⟨(ν K / μ K).toNNReal, ⟨?_, ?_⟩, ?_⟩
  · exact ENNReal.toNNReal_pos hpos.ne' hfin
  · rwa [ENNReal.coe_toNNReal hfin]
  · intro c hc
    apply ENNReal.coe_injective
    rw [ENNReal.coe_toNNReal hfin]
    have hh := congrArg (fun m : Measure L => m (K : Set L)) hc.2
    simp only [smul_apply, smul_eq_mul] at hh
    rw [hh, ENNReal.mul_div_cancel_right hμ0 hμfin]

theorem right_unique_positive_scale (ν μ : Measure L) [ν.Regular] [μ.Regular]
    [IsMulRightInvariant ν] [IsMulRightInvariant μ] (hν : ν ≠ 0) (hμ : μ ≠ 0) :
    ∃! c : ℝ≥0, 0 < c ∧ ν = (c : ℝ≥0∞) • μ := by
  obtain ⟨hνreg, _, hν₀⟩ := inverse_is_left_haar ν hν
  obtain ⟨hμreg, _, hμ₀⟩ := inverse_is_left_haar μ hμ
  letI := left_haar_of_nonzero ν.inv hν₀
  letI := left_haar_of_nonzero μ.inv hμ₀
  obtain ⟨c, ⟨hc, heq⟩, huniq⟩ := unique_positive_scale ν.inv μ.inv
  have inv_smul (a : ℝ≥0∞) (m : Measure L) : (a • m).inv = a • m.inv :=
    Measure.map_smul a m Inv.inv
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · simpa only [inv_smul, Measure.inv_inv] using congrArg Measure.inv heq
  · rintro d ⟨hd, h⟩
    exact huniq d ⟨hd, by simpa only [inv_smul] using congrArg Measure.inv h⟩

theorem right_translate_scale (ν : Measure L) [IsHaarMeasure ν] (h : L) :
    ∃! c : ℝ≥0, 0 < c ∧ map (fun x => x * h⁻¹) ν = (c : ℝ≥0∞) • ν :=
  unique_positive_scale (map (fun x => x * h⁻¹) ν) ν

omit [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem right_translate_apply (ν : Measure L) (h : L) {E : Set L}
    (hE : MeasurableSet E) :
    map (fun x => x * h⁻¹) ν E = ν ((fun x => x * h) '' E) := by
  rw [map_apply (measurable_mul_const _) hE]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨x * h⁻¹, hx, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    change (y * h) * h⁻¹ ∈ E
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hy

omit [SecondCountableTopology L] in
theorem continuous_integral_right_translate (μ : Measure L) [μ.Regular]
    {f : L → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun h : L => ∫ x, f (x * h) ∂μ) := by
  letI : μ.inv.Regular := regular_inv_iff.mpr inferInstance
  refine (continuous_integral_apply_inv_mul (μ := μ.inv) hf hc).congr fun h => ?_
  change (∫ x, f (x⁻¹ * h) ∂(Measure.map (MeasurableEquiv.inv L) μ)) = _
  rw [integral_map_equiv]
  simp

omit [SecondCountableTopology L] in
theorem compact_normalized_haar [CompactSpace L] (ν : Measure L) [IsHaarMeasure ν] :
    let μ := (ν univ)⁻¹ • ν
    IsProbabilityMeasure μ ∧ IsHaarMeasure μ ∧ IsMulRightInvariant μ ∧
      ∀ η : Measure L, IsProbabilityMeasure η → IsHaarMeasure η → η = μ := by
  let μ := (ν univ)⁻¹ • ν
  have hpos : ν univ ≠ 0 := (isOpen_univ.measure_pos ν univ_nonempty).ne'
  have hfin : ν univ ≠ ⊤ := isCompact_univ.measure_ne_top
  letI : IsHaarMeasure μ := IsHaarMeasure.smul ν (ENNReal.inv_ne_zero.mpr hfin)
    (ENNReal.inv_ne_top.mpr hpos)
  letI : IsProbabilityMeasure μ := ⟨by
    change (((ν univ)⁻¹ • ν) univ) = 1
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]⟩
  refine ⟨inferInstance, inferInstance, ⟨fun g => ?_⟩, fun η _ _ => ?_⟩
  · letI : IsProbabilityMeasure (map (· * g) μ) :=
      isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
    exact isHaarMeasure_eq_of_isProbabilityMeasure _ _
  · exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem right_invariant_iff_modularCharacter (ν : Measure L) [IsHaarMeasure ν] [InnerRegular ν] :
    IsMulRightInvariant ν ↔ ∀ h : L, modularCharacterFun h⁻¹ = 1 := by
  constructor
  · intro H h
    obtain ⟨c, _, huniq⟩ := right_translate_scale ν h
    exact (huniq _ ⟨modularCharacterFun_pos _, map_right_mul_eq_modularCharacterFun_smul ν _⟩).trans
      (huniq 1 ⟨zero_lt_one, by simp [map_mul_right_eq_self]⟩).symm
  · intro H
    refine ⟨fun h => ?_⟩
    have h1 : modularCharacterFun h = 1 := by simpa only [inv_inv] using H h⁻¹
    rw [map_right_mul_eq_modularCharacterFun_smul, h1, one_smul]

omit [SecondCountableTopology L] in
theorem continuous_modularCharacter (ν : Measure L) [ν.Regular] [IsHaarMeasure ν] :
    Continuous (fun h : L => modularCharacterFun h⁻¹) := by
  obtain ⟨⟨f, hf⟩, hc, hn, h_one⟩ :
      ∃ f : C(L, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 := exists_continuous_nonneg_pos 1
  have hnonzero : (∫ x, f x ∂ν) ≠ 0 :=
    (hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn h_one).ne'
  apply continuous_induced_rng.mpr
  change Continuous (fun h : L => (modularCharacterFun h⁻¹ : ℝ))
  have h_cont := ((continuous_integral_right_translate ν hf hc).comp continuous_inv).div_const
    (∫ x, f x ∂ν)
  refine h_cont.congr fun h => ?_
  change (∫ x, f (x * h⁻¹) ∂ν) / (∫ x, f x ∂ν) = (modularCharacterFun h⁻¹ : ℝ)
  rw [modularCharacterFun_eq_haarScalarFactor ν, haarScalarFactor_eq_integral_div _ _ hf hc hnonzero,
    integral_map (measurable_mul_const _).aemeasurable hf.aestronglyMeasurable]

omit [SecondCountableTopology L] in
theorem integral_right_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure L) [IsHaarMeasure ν] [InnerRegular ν]
    (f : L → E) (h : L) :
    (∫ x, f (x * h) ∂ν) = modularCharacterFun h • ∫ x, f x ∂ν := by
  calc
    _ = ∫ x, f x ∂(map (· * h) ν) := (integral_map_equiv (MeasurableEquiv.mulRight h) f).symm
    _ = _ := by rw [map_right_mul_eq_modularCharacterFun_smul, integral_smul_nnreal_measure]

omit [SecondCountableTopology L] in
theorem lintegral_right_translate (ν : Measure L) [IsHaarMeasure ν] [InnerRegular ν]
    (f : L → ℝ≥0∞) (h : L) :
    (∫⁻ x, f (x * h) ∂ν) = modularCharacterFun h • ∫⁻ x, f x ∂ν := by
  calc
    _ = ∫⁻ x, f x ∂(map (· * h) ν) := (lintegral_map_equiv f (MeasurableEquiv.mulRight h)).symm
    _ = _ := by rw [map_right_mul_eq_modularCharacterFun_smul, lintegral_smul_measure]


/-- The factor for the right translate of a set, in the convention ν(Eh) = Δ(h)ν(E). -/
def rightSetCharacter : L →* ℝ≥0 where
  toFun h := modularCharacterFun h⁻¹
  map_one' := by rw [inv_one, modularCharacterFun_map_one]
  map_mul' g h := by rw [mul_inv_rev, modularCharacterFun_map_mul, mul_comm]

theorem right_set_character_unique (ν : Measure L) [ν.Regular] [IsHaarMeasure ν] [InnerRegular ν] :
    ∃! Δ : L →* ℝ≥0, Continuous Δ ∧ (∀ h, 0 < Δ h) ∧
      ∀ h, map (· * h⁻¹) ν = (Δ h : ℝ≥0∞) • ν := by
  refine ⟨rightSetCharacter, ⟨continuous_modularCharacter ν, fun h => modularCharacterFun_pos _,
    fun h => map_right_mul_eq_modularCharacterFun_smul ν _⟩, ?_⟩
  rintro Δ ⟨_, hpos, hmap⟩
  apply MonoidHom.ext
  intro h
  obtain ⟨c, _, huniq⟩ := right_translate_scale ν h
  exact (huniq _ ⟨hpos h, hmap h⟩).trans
    (huniq _ ⟨modularCharacterFun_pos _, map_right_mul_eq_modularCharacterFun_smul ν _⟩).symm

omit [SecondCountableTopology L] [BorelSpace L] [MeasurableSpace L] in
theorem modularCharacterFun_eq_inv_rightSetCharacter (h : L) :
    modularCharacterFun h = (rightSetCharacter h)⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ (modularCharacterFun_pos h⁻¹).ne').mp
  rw [← modularCharacterFun_map_mul, mul_inv_cancel, modularCharacterFun_map_one]

end TraceFormulas.HaarBasics
