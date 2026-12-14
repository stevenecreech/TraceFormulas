import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory Filter
open scoped Real Topology

namespace TraceFormulas.Volume01.A.Chapter02.Section01

theorem coefficient_interval_formula (h : ℝ) [Fact (0 < h)]
    (f : AddCircle h → ℂ)
    (_hf : IntervalIntegrable (fun x : ℝ => f (x : AddCircle h)) volume 0 h) (n : ℤ) :
    fourierCoeff f n =
      (1 / h : ℝ) • ∫ x in (0 : ℝ)..h,
        f (x : AddCircle h) * Complex.exp (2 * π * Complex.I * (-n : ℤ) * x / h) := by
  rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change fourier (-n) (x : AddCircle h) * f (x : AddCircle h) = _
  rw [fourier_coe_apply]
  exact mul_comm _ _

theorem coefficient_single_mode (h : ℝ) [Fact (0 < h)] (m n : ℤ) :
    fourierCoeff (@fourier h m) n = if n = m then 1 else 0 := by
  rw [← fourierCoeff_toLp (@fourier h m) n, ← fourierBasis_repr,
    HilbertBasis.repr_apply_apply, coe_fourierBasis]
  exact orthonormal_iff_ite.mp orthonormal_fourier n m

theorem mode_orthogonality_interval (h : ℝ) [Fact (0 < h)] (m n : ℤ) :
    (1 / h : ℝ) • ∫ x in (0 : ℝ)..h,
      Complex.exp (2 * π * Complex.I * m * x / h) *
        Complex.exp (2 * π * Complex.I * (-n : ℤ) * x / h) =
      if m = n then (1 : ℂ) else 0 := by
  calc
    _ = fourierCoeff (@fourier h m) n := by
      rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      change _ = fourier (-n) (x : AddCircle h) * fourier m (x : AddCircle h)
      rw [fourier_coe_apply, fourier_coe_apply]
      exact mul_comm _ _
    _ = _ := by simp only [coefficient_single_mode, eq_comm]

theorem coefficient_finite_polynomial (h : ℝ) [Fact (0 < h)] (S : Finset ℤ)
    (a : ℤ → ℂ) (n : ℤ) :
    fourierCoeff (fun z : AddCircle h => ∑ m ∈ S, a m * fourier m z) n =
      if n ∈ S then a n else 0 := by
  classical
  have hsum (m : ℤ) : Integrable
      (fun z : AddCircle h => a m * (fourier (-n) z * fourier m z)) AddCircle.haarAddCircle := by
    exact (continuous_const.mul ((fourier (-n)).continuous.mul (fourier m).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ z : AddCircle h, ∑ m ∈ S, a m * (fourier (-n) z * fourier m z)
          ∂AddCircle.haarAddCircle := by
      simp only [fourierCoeff, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    _ = ∑ m ∈ S, a m * fourierCoeff (@fourier h m) n := by
      rw [integral_finset_sum S (fun m _ => hsum m)]
      simp only [integral_const_mul, fourierCoeff, smul_eq_mul]
    _ = _ := by
      simp only [coefficient_single_mode, mul_ite, mul_one, mul_zero]
      simp

theorem coefficient_of_uniform_series (h : ℝ) [Fact (0 < h)] (a : ℤ → ℂ)
    (f : AddCircle h → ℂ)
    (hs : TendstoUniformly (fun (N : ℕ) (z : AddCircle h) =>
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a m * fourier m z) f atTop) (n : ℤ) :
    fourierCoeff f n = a n := by
  let P (N : ℕ) : C(AddCircle h, ℂ) :=
    ⟨fun z => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a m * fourier m z,
      continuous_finset_sum _ (fun m _ => continuous_const.mul (fourier m).continuous)⟩
  let F : C(AddCircle h, ℂ) :=
    ⟨f, hs.continuous (.of_forall fun N => (P N).continuous)⟩
  have hlim : Tendsto P atTop (𝓝 F) := ContinuousMap.tendsto_iff_tendstoUniformly.mpr hs
  have hc : Continuous (fun g : C(AddCircle h, ℂ) => fourierCoeff g n) := by
    simp_rw [← fourierCoeff_toLp, ← fourierBasis_repr, HilbertBasis.repr_apply_apply]
    exact continuous_const.inner (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ).continuous
  apply tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto F).comp hlim) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop n.natAbs] with N hN
  change fourierCoeff (fun z : AddCircle h => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    a m * fourier m z) n = a n
  rw [coefficient_finite_polynomial, if_pos]
  exact Finset.mem_Icc.mpr (by omega)

end TraceFormulas.Volume01.A.Chapter02.Section01
