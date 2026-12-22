import Critical.OriginNoisePower
import Critical.OriginScaleJet

/-! Differentiate the actual integrated contractions along the coupled
scale chart. This also covers non-radial real mollifiers. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Gaussian
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Origin Trajectory.Body TwoLoop.Physical TwoLoop.Return Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open Filter Topology RollingNoise RollingNoise.Six Difference
variable {r : ℝ} {Y : Ω → Surface r} {Q : KineticMatrix}

def noiseJet (Y : Ω → Surface r) (u : Range r) (z : Ω) :=
  (-(u:ℝ)) • Y z (u,u)

theorem slope_noise_mean (hr : 0 < r) (hc : Coupled φ W Y) (u : Range r)
    (he : (u:ℝ) = i.ε) (hi : r < i.ε) (k : I) :
    let F z := linear k (noiseJet Y u z)
    Integrable F μ ∧ (∫ z, F z ∂μ) = 0 := by
  obtain ⟨C,t,j,hj,h⟩ := hc.secants hr u i he hi
  intro F
  have hh : F = fun z => linear k ((-i.ε) • Y z (u,u)) := by
    funext z
    unfold F noiseJet
    rw [he]
  rw [hh]
  refine h.linear (linear k) (fun n => (linear_sample φ W (j n) k).1)
    (linear_sample φ W i k).1 ?_
  refine tendsto_const_nhds.congr (fun n => ?_)
  rw [(linear_sample φ W (j n) k).2,(linear_sample φ W i k).2,sub_self,zero_div]

theorem slope_energy_mean (hr : 0 < r) (hc : Coupled φ W Y) (u : Range r)
    (he : (u:ℝ) = i.ε) (hi : r < i.ε) (k : I)
    (hQ : ∀ l, a.a.ω l = matrixSymbol Q l)
    (hm : ModesAt φ i.ε a.S Q 1 0) :
    let F z := bilinear a k (noiseJet Y u z) (φ.sample W i.ε z) +
      bilinear a k (φ.sample W i.ε z) (noiseJet Y u z)
    Integrable F μ ∧ (∫ z, F z ∂μ) = mode φ i.ε a.S Q 1 0 k := by
  obtain ⟨C,t,j,hj,h⟩ := hc.secants hr u i he hi
  intro F
  have hh : F = fun z => bilinear a k ((-i.ε) • Y z (u,u)) (φ.sample W i.ε z) +
      bilinear a k (φ.sample W i.ε z) ((-i.ε) • Y z (u,u)) := by
    funext z
    unfold F noiseJet
    rw [he]
  rw [hh]
  refine h.quadratic (bilinear a k) (fun n => (energy_mean a φ W (j n) k hQ).1)
    (energy_mean a φ W i k hQ).1 (square_sample φ W i) ?_
  have hd : HasDerivAt (fun x => shifted φ (i.ε*Real.exp (-x)) a.S Q k)
      (mode φ i.ε a.S Q 1 0 k) 0 := by
    simpa only [one_pow,mul_zero,add_zero,one_mul] using hm.deriv k
  have ht : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.small,.of_forall h.ne⟩
  refine (hd.tendsto_slope_zero.comp ht).congr (fun n => ?_)
  rw [(energy_mean a φ W (j n) k hQ).2,(energy_mean a φ W i k hQ).2]
  simp only [Function.comp_apply,zero_add,neg_zero,Real.exp_zero,mul_one,hj n,
    smul_eq_mul,div_eq_inv_mul]

theorem mode_formula {g w : ℝ} (hm : ModesAt φ i.ε a.S Q 1 0) (k : I) :
    mode φ i.ε a.S Q g w k =
      g^2*mode φ i.ε a.S Q 1 0 k+w*shifted φ i.ε a.S Q k := by
  apply HasSum.tsum_eq
  refine (((hm.jet k).mul_left (g^2)).add ((hm.value k).mul_left w)).congr_fun ?_
  intro l
  simp only [covarianceJet]
  ring

end Critical.Shield.Method.Vary.Gauge.Gaussian
