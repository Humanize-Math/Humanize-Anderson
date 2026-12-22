import PaperAlignment.EarlierPanelResidual
import PaperAlignment.EarlierDriftChange

/-! Simultaneous control of both marked amplitude and residual costs for all candidate old layers. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

theorem earlier_drift_residual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ θ Z : ℝ)
    (n : ℕ) (g : EarlierDrift) (hZ : 30 ≤ Z) :
    ∀ᶠ N in atTop, ∀ {A C y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → d.ThermalReserve 256 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (t : d.TrueTable hk e X Z n g₀ K₂),
      (∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        let b := d.site hi
        let C₀ := pulsePrice (d.point e).S b.S (g.L*A^2) A g.κ
        C₀*(2*A^25+5)^4 * (2*(A^2*(A^2*Real.exp y)))^4 ≤ A^((largePower θ (chosenPower Z) (2*n))*2*5+127)) ∧
      ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 256 Y (Real.exp (-K₂*A)) ∧ ∀ᵐ z ∂ν₀,
        ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) ≤
          scaling w A (Tangent.Radii.radius N A θ 0) X * Y z := by
  let f := largePower θ (chosenPower Z) (2*n)*2
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((true_rates f g.hκ g.hγ g.L (historyExponent m) (K₂+1)).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (10:ℝ),
    eventually_ge_atTop ((2*(2*n)+1:ℕ):ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hcount hN A C y s w d k hk hr hres hl hu hs X e g₀ t
  have ha := hn'.trans d.fit.low
  obtain ⟨hc,hf⟩ := hT A (hn.trans d.fit.low)
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a < Tangent.Radii.count N A θ := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans_lt hk
  let b (a : I) := d.site (hi a).le
  let L (a : I) := pulseLoss (d.point e).S (b a).S (g.L*A^2) A g.γ
  have hL (a : I) : 0 ≤ L a := by
    have := (d.point e).positive
    have hb := (b a).positive
    unfold L pulseLoss
    positivity
  have ht (a : I) := candidate_range d.fit hr hk ha hl hu hs a
  have hq (a : I) := d.point_ratios (hi a).le e ha hZ (ht a).1 (ht a).2.1
  have ha' : (d.point e).S ≤ 1 := by
    rw [d.point_time]
    exact pow_le_one₀ (Real.exp_pos _).le t.slender.1
  refine ⟨?_,?_⟩
  · intro a j hj b₀ C₀
    exact (hc (d.point_time e) ha' (d.restart_floor (hi a).le hN) (hq a).2).1
  choose U hU hU' using fun a : I => d.operator_envelope hres (by decide) (hi a).le X hf
  have hY (a : I) : Bound ν₀ 256 (fun z => L a * ‖U a z‖) (Real.exp (-(K₂+1)*A)) := by
    refine ((hU a).norm.scale (L a)).mono ?_
    rw [Real.norm_of_nonneg (hL a)]
    exact (hc (d.point_time e) ha' (d.restart_floor (hi a).le hN) (hq a).2).2
  obtain ⟨Y,hY',hY''⟩ := pack_errors (hcount.trans d.fit.low) hY
  refine ⟨Y,hY',?_⟩
  filter_upwards [ae_all_iff.mpr hU'] with z hz a j hj b₀ T₀
  have hσ := (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).le
  refine (mul_le_mul_of_nonneg_left (hz a) (hL a)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hY'' z a) hσ

end Board
end Gauge
end Critical.Shield.Method.Vary