import PaperAlignment.PowerLensImmediateCalibration
import PaperAlignment.PowerLensImmediateRestarts
import Critical.AnnulusFreeGradientTwinDone
import Critical.MeterSensorSignals
import Critical.AnnulusFrozenRegister
import Critical.AlarmAlignTube

/-! Generating the complete register and all earlier restarts at the
    current weighted norm, without a common global flat bound. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensImmediateGenerate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000
set_option Elab.async false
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
open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}
namespace Board
open Alarm.OffBall Alarm.Selection FlatBoard Tangent.Match

theorem SensorSetup.moving_register {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
    ∀ᶠ M in atTop, ∃ r o : ℕ, recentDepth θ ≤ r ∧
    ∀ D v : ℕ, r+4 ≤ D → 15 ≤ D →
    ∀ᶠ N in atTop, ∀ {A C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {X : Column} {H : ℝ}, 0 ≤ H →
      ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ Real.exp (13*A)*H →
      forward (Tangent.Radii.radius N A θ 0) x.2.1 X ≠ 0 →
      ∀ {j l : ℕ}, j < Tangent.Radii.count N A θ → l ∈ between s N θ j →
      (∀ i ≤ j, d.physicalReadings.D i X ≤ A^(j-i)*H) →
      A^o * s.grid.t 0 < s.grid.t (l+1) →
      let a₁ := A^(r+13)*H/scaling (-A,x,0) A (Tangent.Radii.radius N A θ 0) X
      let L := frozenExponent q m.H K+100
      d.Restarts j l (j-r) D 15 a₁ (Real.exp (L*A)) X ∧
      d.Register J j l (j-r) D 15 a₁ (Real.exp (L*A)) X ∧ Margin A θ D v := by
  have hd : DecisionJets W φ m B := sensor_jets W φ m B
  have hrows := g.paired_rows hcover hB family hT hh hδ hβ hgauge
  have hwin := g.moving_windows hcover hB family hT hh hδ hβ hgauge hd
  have hc' : 0 ≤ crudePrice m := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [
    motion_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hgauge,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),hrows,hwin] with R hcal hs hrows hwin
  filter_upwards [hcal,ht.eventually hs,hrows,hwin] with J hcal hs hrows hwin
  intro θ hθ ht'
  filter_upwards [hrows hθ ht'] with M hrows
  obtain ⟨r,o,hr,hwin⟩ := hwin θ M hθ
  refine ⟨r,o,hr,?_⟩
  intro D v hD hv
  obtain ⟨T,hT'⟩ := eventually_atTop.mp ((hcal.and hs).and (eventual_margin θ D v))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ),
    retention W φ m B hh,hrows,hwin,eventually_ge_atTop |M|,count_length θ]
    with N hT hN hret hrows hwin hm hlen
  intro A C x s d hreg hs₀' hrun X H hH hvel hne j l hj hl hX hy a₁ L
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hs₀'
  let h := d.room.self_of_nhds
  have hA := s.pos
  have hh₀ : A/2 ≤ -(-A,x,(0:State)).1 := by
    change A/2 ≤ - -A
    linarith only [hA]
  have hx : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hw.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨⟨hcal,hs⟩,hp,hmarg⟩ := hT' A (hT.trans d.fit.low)
  specialize hs h hs' hrun
  have hu (j : ℕ) (h : j ≤ Tangent.Radii.count N A θ) :
      Real.log (Tangent.Radii.radius N A θ j) < -β*A := (d.radius_upper h).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hβ hA.le,hA])
  have hs₁ : d.SafeCost := by
    intro j h
    apply hs
    have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    have ht₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq he
    exact s.grid.first_le ((hu j h).le.trans (s.grid.first_spec ht₀ he.ge).2.2)
  have hthrough : Through (s.rolling (-(-A,x,(0:State)).1) x) P (-A/100) (2*R) := by
    change Through (s.rolling (- -A) x) P (-A/100) (2*R)
    rw [neg_neg,s.through_all]
    intro i hi y hy hu
    exact hrun i hi y hy (hu.trans (by linarith only [mul_le_mul_of_nonneg_right hβ hA.le,hA]))
  have hrow := (hrows d hg.le hx hw hthrough).1
  have hnoise (k : ℕ) (hk : k ≤ Tangent.Radii.count N A θ) : d.NoiseAgrees k :=
    (hd d.room.self_of_nhds (s.scheduled d.fit d.small hk).bound).2.2 _
  have hsource : d.SourceRows j 3 := fun k _ _ hk => ⟨hnoise k hk.le,hrow k hk.le⟩
  have hline : d.SensorLine := ⟨fun _ hl => d.room.self_of_nhds.rate_sensor hl,
    fun l hl => d.room.self_of_nhds.contact_sensor hl.le (s.grid.arc_right l)⟩
  have hcalc : ∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi :=
    fun i _ hi => hcal h d.room hw hq' hrun (s.scheduled d.fit d.small hi) (hu i hi)
  have hnear (i : ℕ) (hi : j-r ≤ i) (hi' : i ≤ j) :
      d.physicalReadings.D i X ≤ A^r * H :=
    (hX i hi').trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low) (by omega)) hH)
  refine ⟨hwin d d.sensor_signals hline hw hthrough hs₀ hreg hs₁ hH hvel hj hl hX hy hne
    hsource hD hv,?_,hmarg⟩
  have hL : 10 ≤ L := by
    unfold L
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  exact d.retained_register (hret d hh₀ hs₀) hs₁ hj hl hw
    ((Nat.cast_le.mpr hj).trans (hlen d.fit)) hcalc (hm.trans d.fit.low) hL hH hvel
      ((balancing_norm s.pos.le hne).trans hvel) hp hnear


end Board
end Gauge
end Critical.Shield.Method.Vary
end
