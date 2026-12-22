import Critical.TransitHeatFace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatEventInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}


/-- Local averaging on a subevent preserves the finite-block gain. The exponent is
1/2 - 1/128, since the global bound is a 128th moment. -/
theorem event_moment {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Z → ℂ} (hf : AEStronglyMeasurable f μ)
    {g : Z → ℝ} (he : ∀ᵐ z ∂μ, ‖f z‖^2 = g z)
    {M : ℝ} (hm : 0 ≤ M) (hc : eLpNorm f 128 μ ≤ ENNReal.ofReal M) :
    Cost μ g (M * (μ.real univ)^(63/128:ℝ)) := by
  let D := M * (μ.real univ)^(63/128:ℝ)
  have hd : 0 ≤ D := by unfold D; positivity
  have hh : eLpNorm f ((2:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal D := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num :
      ((2:ℕ):ℝ≥0∞) ≤ 128) hf).trans ?_
    unfold D
    rw [ENNReal.ofReal_mul hm,← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top μ univ)]
    refine mul_le_mul hc ?_ bot_le bot_le
    norm_num
  have hi : MemLp f ((2:ℕ):ℝ≥0∞) μ := ⟨hf,hh.trans_lt ENNReal.ofReal_lt_top⟩
  have hi' := hi.integrable_norm_pow (by decide)
  refine ⟨hi'.congr he,?_⟩
  rw [← integral_congr_ae he]
  have hx := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hd hh) 2
  rw [hi.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)] at hx
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at hx
  have hp : 0 ≤ ∫ z, ‖f z‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hp _),← Real.rpow_mul_natCast hp,
    inv_mul_cancel₀ (by norm_num : ((2:ℕ):ℝ) ≠ 0),Real.rpow_one] at hx
  exact hx


theorem measured_power (hm : AEStronglyMeasurable (p.blockRow h a X U) ν)
    (t : UnitTorus × UnitTorus) : AEStronglyMeasurable (p.blockEntry h a X U t) ν := by
  have hc : Continuous (fun T : UnitTorusOperator => (((a₀).S^3:ℝ):ℂ) *
      physicalHeatSmoothedKernel (warm_pos (a₀).positive) T t) := by
    unfold physicalHeatSmoothedKernel
    fun_prop
  exact hc.comp_aestronglyMeasurable hm

theorem measured_terminal (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    (hm : AEStronglyMeasurable (p.blockRow h a X U) ν) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    AEStronglyMeasurable (p.terminal h v (p.shiftedJet h v U)) ν := by
  intro v
  exact hm.neg.congr ((p.blockRow_eq h hw hx (a := a) (U := U)).mono fun _ hz =>
    (congrArg Neg.neg hz).trans (neg_neg _))

theorem power_event (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    (hm : AEStronglyMeasurable (p.blockRow h a X U) ν) {D : ℝ} (hd : 0 ≤ D)
    (he : p.blockNorm h a X U ≤ ENNReal.ofReal D)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ ν) (t : UnitTorus × UnitTorus) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    Cost μ (fun z => power (a₀) (p.terminal h v (p.shiftedJet h v U) z) t)
      (D * (μ.real univ)^(63/128:ℝ)) :=
  event_moment ((p.measured_power h hm t).mono_measure hμ)
    (ae_mono hμ (p.blockEntry_power h hw hx t)) hd
    ((eLpNorm_mono_measure _ hμ).trans ((le_iSup _ t).trans he))

theorem window_event (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    (hm : AEStronglyMeasurable (p.blockRow h a X U) ν) {D : ℝ} (hd : 0 ≤ D)
    (he : p.blockNorm h a X U ≤ ENNReal.ofReal D)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ ν)
    (c : UnitTorus) {R : ℝ} (hR : 0 < R) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    Cost μ (fun z => Backheat.localEnergy (warm_pos (a₀).positive)
      (p.terminal h v (p.shiftedJet h v U) z) c R)
      ((8*R)^4*(D*(μ.real univ)^(63/128:ℝ))/(a₀).S^3) := by
  intro v
  have hc := Backheat.local_cost (a₀) ((p.measured_terminal h hw hx hm).mono_measure hμ)
    (.of_forall fun t => p.power_event h hw hx hm hd he hμ t) c hR
  have hp := (a₀).positive
  constructor
  · have hm := hc.1.const_mul ((a₀).S^6)⁻¹
    exact hm.congr (.of_forall fun _ => inv_mul_cancel_left₀ (by positivity) _)
  · have hm := hc.2
    rw [integral_const_mul] at hm
    rw [div_pow,← pow_mul,le_div_iff₀' (by positivity)]
    exact hm

end Gauge.Shot
end Critical.Shield.Method.Vary
