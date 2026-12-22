import Critical.FastWaveRare
import Critical.FastWavePhysical
import Critical.AlarmMassClip

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastWaveClampInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

local instance fastWaveClampVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

private def over (B : ℝ) (i : Cutoff) : Set FieldSample :=
  {g | clampedPotential B i.strength i.ε g ≠ rawPotential i.strength i.ε g}

private theorem over_measurable (B : ℝ) (i : Cutoff) : MeasurableSet (over B i) := by
  let E (z : UnitTorus) := {g : FieldSample |
    clampedPotential B i.strength i.ε g z = rawPotential i.strength i.ε g z}
  have he (z : UnitTorus) : IsClosed (E z) := by
    have hc : Continuous (fun g : FieldSample => coupling i.strength i.ε * (g z).re) :=
      continuous_const.mul (Complex.continuous_re.comp (continuous_eval_const z))
    exact isClosed_eq (Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min hc))) (Complex.continuous_ofReal.comp hc)
  have heq : over B i = (⋂ z, E z)ᶜ := by
    ext g
    change (clampedPotential B i.strength i.ε g ≠ rawPotential i.strength i.ε g) ↔
      g ∉ ⋂ z, E z
    constructor
    · exact fun hg hm => hg (ContinuousMap.ext (fun z => Set.mem_iInter.mp hm z))
    · exact fun hm hg => hm (Set.mem_iInter.mpr fun z => DFunLike.congr_fun hg z)
  rw [heq]
  exact (isClosed_iInter he).isOpen_compl.measurableSet


def topState (N : ℝ) : State := (0,2*Real.pi/Real.sqrt N,0)

theorem top_inside (hN : 0 < N) : Inside N (topState N) := by
  constructor
  · change 2*Real.pi/Real.sqrt N*Real.sqrt N ∈ _
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hN).ne']
    exact ⟨by linarith only [Real.pi_pos],le_rfl⟩
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change ‖(0:Lifts.MatrixData)‖ ≤ _
    norm_num

def clampBad : Set (ℕ → Ω) :=
  let p := record s.pos (topState N)
  φ.sample (Seed.copy W 0) p.i.ε ⁻¹' over B p.i

theorem clamp_rare :
    (Seed.product P : Measure (ℕ → Ω)).real s.clampBad ≤ Real.exp (-180*N) := by
  let i := (record s.pos (topState N)).i
  change ((Seed.product P : Measure (ℕ → Ω)) (φ.sample (Seed.copy W 0) i.ε ⁻¹' over B i)).toReal ≤ _
  rw [← Resampling.event φ (Seed.copy W 0) i (over_measurable B i)]
  exact (s.start (topState N)).price

def clamp (x : State) (z : ℕ → Ω) :=
  let i := (record s.pos x).i
  (⟪unitVector,initialEffectivePotential B i.strength i.ε 0
    (φ.sample (Seed.copy W 0) i.ε z) unitVector⟫_ℂ).re

theorem clamp_measurable (x : State) : Measurable (s.clamp x) := by
  let i := (record s.pos x).i
  have hc : Continuous (fun f => (⟪unitVector,
      initialEffectivePotential B i.strength i.ε 0 f unitVector⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner
      ((Seed.continuous_potential B i.strength i.ε 0).clm_apply continuous_const))
  exact hc.measurable.comp (φ.measurable_sample _ _)

theorem clamp_integral (x : State) (z : ℕ → Ω) :
    let i := (record s.pos x).i
    s.clamp x z = ∫ y, (clampedPotential B i.strength i.ε
      (φ.sample (Seed.copy W 0) i.ε z) y).re := by
  simp only [clamp,initialEffectivePotential,constant_integral,
    ContinuousMap.sub_apply,ContinuousMap.const_apply,Complex.ofReal_zero,
    sub_zero]

def capLimit (B N : ℝ) := B / (Real.exp (-N))^2

theorem clamp_bound (x : State) (z : ℕ → Ω) :
    |s.clamp x z| ≤ capLimit B N := by
  let i := (record s.pos x).i
  rw [s.clamp_integral,← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le_const
      (μ := (volume : Measure UnitTorus)) (C := B/i.ε^2)
      (f := fun y => (clampedPotential B i.strength i.ε
        (φ.sample (Seed.copy W 0) i.ε z) y).re) (.of_forall fun y =>
      (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans
        (clampedPotential_abs_le (s.start x).hb.le _ _ _)))
  simpa only [measureReal_univ_eq_one,mul_one,i,record_scale] using hh

theorem clamp_exact :
    ∀ᵐ z ∂(Seed.product P : Measure (ℕ → Ω)), z ∉ s.clampBad → ∀ x : State, Inside N x →
      s.clamp x z = x.2.1 * constantMode (Seed.copy W 0) z := by
  let j := (record s.pos (topState N)).i
  let V := Seed.copy W 0
  have hh := ae_integral_mollified_actual_noise_eq_constant V φ j.positive
  filter_upwards [hh] with z hz h₀ x hx
  let i := (record s.pos x).i
  have hB := (s.start x).hb.le
  have hi : coupling i.strength i.ε = x.2.1 := (values s.pos _ hx).2.1
  have hj : coupling j.strength j.ε = 2*Real.pi/Real.sqrt N :=
    (values s.pos _ (top_inside s.pos)).2.1
  have hε : i.ε = j.ε := (record_scale s.pos _).trans (record_scale s.pos _).symm
  have hu : coupling i.strength i.ε ≤ coupling j.strength j.ε := by
    rw [hi,hj,le_div_iff₀ (Real.sqrt_pos.mpr s.pos)]
    exact hx.strength.2
  have hp : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he : clampedPotential B j.strength j.ε (φ.sample V j.ε z) =
      rawPotential j.strength j.ε (φ.sample V j.ε z) := not_ne_iff.mp h₀
  have h : clampedPotential B i.strength i.ε (φ.sample V i.ε z) =
      rawPotential i.strength i.ε (φ.sample V i.ε z) := by
    refine (clampedPotential_eq_iff hB _).mpr ?_
    intro y
    have hh := (clampedPotential_eq_iff hB _).mp he y
    rw [abs_mul,abs_of_pos hp]
    rw [abs_mul,abs_of_pos (hp.trans_le hu)] at hh
    refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_
    rwa [hε]
  rw [s.clamp_integral]
  change (∫ y, (clampedPotential B i.strength i.ε (φ.sample V i.ε z) y).re) = _
  rw [h]
  change (∫ y, (φ.sample V j.ε z y).re) = constantMode V z at hz
  simp only [rawPotential,ContinuousMap.coe_mk,Complex.ofReal_re,integral_const_mul]
  rw [hi,hε,hz]

end Gauge
end Critical.Shield.Method.Vary

