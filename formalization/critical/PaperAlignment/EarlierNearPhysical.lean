import Critical.AnnulusFreeCrudeJumps
import PaperAlignment.EarlierNearPaid

/-! No fitted cost, direction moment or lower bound for a row denominator is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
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

open Alarm.OffBall Alarm.Selection FlatBoard
theorem SensorSetup.earlier_paid {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
    ∀ᶠ N in atTop, Real.log N ≤ N^(θ/2) ∧
    ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ (X : Column) {H : ℝ},
      ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ), d.MotionPaid hj X H := by
  have hc' : 0 ≤ crudePrice m := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [
    spin_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hgauge,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc)] with R hcal hs
  filter_upwards [hcal,ht.eventually hs] with J hcal hs
  intro θ hθ M
  let c := 256*(1+|M|)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (hcal.and hs)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ),
    retention W φ m B hh,FreeSum.shortage M hθ,FreeSum.aperture_price hθ hc,
    FreeSum.eventual_clearance hθ hc,annular_powers hθ zero_lt_one,
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually
      (eventually_ge_atTop FreeSum.normalPrice)] with N hT hN hr hshort hcol hc' har hw'
  constructor
  · have hg := har.2.2.2.1
    unfold Tangent.Radii.window at hg
    linarith only [hg,har.2.2.2.2.2]
  intro A x s d hw hg hq hrun X H hv j hj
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
  obtain ⟨hcal,hs⟩ := hT' A (hT.trans d.fit.low)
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
  intro r h₀ b i
  exact d.earlier_motion_paid hj (hr d hh₀ hs₀) hs₁ hN har.1 ((norm_nonneg _).trans hv)
    hv hshort hw' (hc' har.2.2.2.2.1 (d.slice_order hj)) hcol hg
    (hcal h d.room hw hq' hrun (s.scheduled d.fit d.small hj.le) (hu j hj.le)) h₀ b i

end Board
end Gauge
end Critical.Shield.Method.Vary