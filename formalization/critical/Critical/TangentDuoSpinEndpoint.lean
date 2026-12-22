import Critical.TangentDuoSpinLow
import Critical.TangentDuoSpinLater
import Critical.AnnulusFreeTerminalCharge
import Critical.AnnulusFreeTerminalPast
import Critical.SpatialRestartOrbitTerminalGreen

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinEndpointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus


open Shot Shot.Backheat Shot.Thermal
theorem spin_endpoint (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hd : DecisionJets W φ m B) (c : ℝ) (o D : ℕ) (ho : 1 ≤ o) :
    ∀ᶠ D₀ in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {N θ M J : ℝ}
      (d : Board s w N θ M) (b : FlatBoard d.room.self_of_nhds θ D₀)
      {i : ℕ} (hi : i < b.grid.part.count) {X : Column} {H : ℝ},
      w ∈ Plate β J A → 1 ≤ θ*Real.log A →
      (∀ j < s.grid.k, ∀ z, d.room.self_of_nhds.mask j z = d.room.self_of_nhds.frozenMask j z) →
      d.room.self_of_nhds.Activation (s.grid.firstFace (b.grid.atTime i)) (Real.exp (-β*A)) →
      0 < H →
      b.EarlierSize i X (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X)
        (Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) H c →
      (((b.grid.scale i)^2 ≤ A^38*s.startTime ∧ b.SpinInitial i X H (A^o)) ∨
        ∃ j, b.SpinPast i X H j D) →
      (0 < i → ∀ k, s.grid.t (s.grid.firstFace (b.grid.atTime i)) ≤ A^36*s.grid.t k →
        b.SpinExcursions hi X H k) →
      b.SpinNear hi X H ∧ b.SpinPrecise hi X H := by
  obtain ⟨a⟩ := pulse_lens_charges q
  obtain ⟨f⟩ := pulse_initial_lenses q
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (relayThreshold f.γ o),
    eventually_ge_atTop (12000*((D+171:ℕ):ℝ)/a.κ)] with D₀ hM hM₀ hM₁
  have ht := Real.tendsto_log_atTop.const_mul_atTop hM
  filter_upwards [spin_coupled (W:=W) (φ:=φ) (B:=B) m 19,
    spin_excursions_early (W:=W) (φ:=φ) (B:=B) q (1+5*o),
    spin_axis_test q Ω a c 1,spin_axis_price a c D hM₁,relay_discount f.pos o hM₀,
    Board.switch_ready W φ m B,eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop (1/β),eventually_ge_atTop (16/β),
    eventually_ge_atTop (1152:ℝ),eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop f.C,ht.eventually (eventually_ge_atTop f.C),
    ht.eventually (eventually_ge_atTop (2+2*φ.radius+2*m.d.φ.radius))]
    with A hfinish hcut htest hprice hdiscount hready hφ hm ha hβ hβ₁ hA hB' hf hf' hwidth
  intro s w N θ M J d b i hi X H hw hlog hs hact hH hV hdata hexc
  have h₀ : 1 ≤ A := by linarith only [hA]
  have h₁ : 2 ≤ D₀*Real.log A := by linarith only [hwidth,φ.radius_nonneg,m.d.φ.radius_nonneg]
  have h₂ : 16 ≤ β*A := (div_le_iff₀' q.beta).mp hβ₁
  have h₃ : 16 ≤ Real.exp (β*A) := by linarith only [h₂,Real.add_one_le_exp (β*A)]
  have h₄ : D₀*Real.log A ≤ A ∧ 15*(D₀*Real.log A) ≤ A^3 := by
    have hu := b.terminal_window_short
    unfold Tangent.Radii.window at hu
    have hl := Nat.cast_nonneg (α:=ℝ) (annulus A θ)
    have hq := pow_le_pow_right₀ h₀ (by decide : (2:ℕ) ≤ 3)
    constructor <;> nlinarith only [h₁,hA,hl,hq,hu]
  have hi' := (b.front_end hi hlog).2
  have hsl : Alarm.Thermal.Slender (b.grid.atTime i) := by
    have he := b.front_slender hi.le (by linarith only [h₂])
    change Alarm.Thermal.Slender (- -b.grid.atTime i) at he
    rwa [neg_neg] at he
  have hr : 0 < b.grid.scale i := Real.exp_pos _
  rcases hdata with ⟨hclock,hinit⟩|⟨j,hpast⟩
  · have htime : s.grid.t (s.grid.firstFace (b.grid.atTime i)) ≤ A^38*s.grid.t 0 := by
      rw [s.grid.start]
      refine (b.front_before i).trans ?_
      rw [b.front_radius]
      exact hclock
    have hb := b.spin_padding hw.1 hi' hwidth
    have hd₀ := hdiscount le_rfl (by linarith only [h₀]) hH.le (b.front i).positive
    obtain ⟨hcalm,hsmall⟩ := b.spin_low hd hs hi hw.1 (b.spin_positive hB hi') hwidth h₄.2
      hb h₃ hA hsl f ho hf hf' hH.le hinit hd₀.1
    exact hfinish b hi hH.le hi' hact htime hcalm ((hcut b hi hH.le hsmall).near hH.le)
  obtain ⟨hl,hb,hquot,hclock,hsensor⟩ := b.spin_gap hpast.1 hpast.2.1 hpast.2.2.1
  have hij := hl.trans_le (s.flat_shot b.grid _).bound
  have hR : b.grid.scale i ≤ 15*(D₀*Real.log A)*b.grid.scale i :=
    le_mul_of_one_le_left hr.le (by linarith only [h₁])
  obtain ⟨hR₀,_,hP⟩ := d.long_interior hw hij (hB'.trans (le_self_pow₀ h₀ (by decide))) hφ hm ha
    (hsensor.trans hR)
  have he := htest b (hready s) (s.flat_shot b.grid j) hV hH
    (le_mul_of_one_le_left hH.le (one_le_pow₀ h₀)) hpast.2.2.2 (b.grid.interval _).2 hpast.2.1
    (le_mul_of_one_le_left hr.le (by linarith only [h₁] : 1 ≤ D₀*Real.log A))
    (mul_le_mul_of_nonneg_right (by rw [one_mul];exact h₄.1) hr.le)
  have hr' : (b.front j).S⁻¹ ≤ Real.exp A^6 := by
    let r := s.flat_shot b.grid j
    have ht' := (hready s).2.2 d.room.self_of_nhds r.bound r.arc
    change (RealAxis.HeatSymbol.time (-(b.grid.atTime j)))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact ht'.start
  have hbound := hprice hH.le (b.front j).positive hr
    (by rw [←show (b.front i).S = b.grid.scale i^2 from b.front_radius i]
        linarith only [hb,(b.front j).positive]) hsl.1 hr' hquot
  have hcalm := b.spin_later hd hs hi hw.1 hl hwidth h₄.2 hR₀ hP h₃
    (hβ.trans (by linarith only [Real.add_one_le_exp A])) (hready s) hsl a hH hV hb he hbound
  have hi₀ : 0 < i := by
    by_contra! hle
    exact (not_le_of_gt hl) (b.terminal_levels (hle.trans (Nat.zero_le _)))
  exact hfinish b hi hH.le hi' hact (hclock.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h₀ (by decide)) (s.grid.pos _).le)) hcalm (hexc hi₀ _ hclock)

end Board
end Gauge
end Critical.Shield.Method.Vary
