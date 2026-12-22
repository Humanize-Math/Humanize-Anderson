import PaperAlignment.CommonPrescribedPoint
import Critical.MeterChord

/-! A white-noise representative may depend on the input. All
almost-sure slope limits below are taken after a sequence has
been fixed. No joint pointwise differentiability is used. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedSequenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {s δ σ ρ B : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (p : ℝ → Exposure Z hₐ s δ) (f : UnitTorusL2)

variable {x v : State} {u : ℕ → ℝ} {D : Operator} {z : Z}

theorem resolvent_sequence
    (hk : ∀ᶠ t in 𝓝 (0:ℝ), ∃ h : matrixCube (G (x+t • v)) (1/8),
      (p t).bare.ref.D = (matrixKinetic (G (x+t • v)) h).D)
    (hu : Tendsto u atTop (𝓝[≠] (0:ℝ)))
    (hd : Tendsto (fun n => (u n)⁻¹ • ((p (u n)).bare.V z - (p 0).bare.V z))
      atTop (𝓝 D)) :
    Chord u (fun n => (p (u n)).resolved z) (fun _ => (p 0).resolved z)
      ((p 0).resolved z) ((p 0).motion z v D) := by
  let R t := (p t).resolved z
  let Y n := (p 0).insertion z v +
    ((u n)⁻¹ • ((p (u n)).bare.V z - (p 0).bare.V z)) * R 0
  have hn : ∀ᶠ n in atTop, u n ≠ 0 := hu.eventually self_mem_nhdsWithin
  have hu₀ := hu.mono_right nhdsWithin_le_nhds
  have hY : Tendsto Y atTop (𝓝 ((p 0).insertion z v + D * R 0)) :=
    (hd.mul_const _).const_add _
  have he : ∀ᶠ n in atTop, R (u n) - R 0 = u n • -(R (u n) * Y n) := by
    filter_upwards [hn,hu₀.eventually (principal_secant p hk)] with n h hn'
    change (p (u n)).resolved z - (p 0).resolved z = _
    rw [← neg_sub,(p 0).finite_gap (p (u n)) z hn',smul_neg,← mul_smul_comm]
    unfold Y
    rw [smul_add,← smul_mul_assoc,smul_inv_smul₀ h]
  have hR : Tendsto (fun n => R (u n)) atTop (𝓝 (R 0)) := by
    have hh := (hu₀.smul hY).norm.const_mul (time s / δ)
    simp only [zero_smul,norm_zero,mul_zero] at hh
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [he] with n h
    rw [h,smul_neg,norm_neg,← mul_smul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((p _).bound _) (norm_nonneg _))
  refine ⟨hn,hR,tendsto_const_nhds,?_⟩
  apply (hR.mul hY).neg.congr'
  filter_upwards [hn,he] with n h h'
  change _ = (u n)⁻¹ • (R (u n)-R 0)
  rw [h',inv_smul_smul₀ h]

theorem detector_sequence (hσ : 0 < σ)
    (hk : ∀ᶠ t in 𝓝 (0:ℝ), ∃ h : matrixCube (G (x+t • v)) (1/8),
      (p t).bare.ref.D = (matrixKinetic (G (x+t • v)) h).D)
    (hu : Tendsto u atTop (𝓝[≠] (0:ℝ)))
    (hd : Tendsto (fun n => (u n)⁻¹ • ((p (u n)).bare.V z - (p 0).bare.V z))
      atTop (𝓝 D)) :
    Tendsto (fun n => ((p (u n)).detector σ f z - (p 0).detector σ f z)/u n)
      atTop (𝓝 (fderiv ℝ (reading hₐ s σ f) ((p 0).resolved z) ((p 0).motion z v D))) := by
  simp_rw [fun t => (p t).applies hσ f z]
  have hh := (resolvent_sequence p hk hu hd).map
    (((p 0).read_smooth hσ f z).hasStrictFDerivAt le_rfl)
  simpa only [smul_eq_mul,div_eq_inv_mul] using hh.vel

#print axioms detector_sequence
end Critical.Shield.Prescribed.Exposure
