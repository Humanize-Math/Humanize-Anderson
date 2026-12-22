import Critical.SpatialRestartAdaptive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartMeanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartMeanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

def oldMean (hk : k ≤ endIndex) (X : TangentV) : Op :=
  ∫ z, d.current hk hk X z ∂ν₀

theorem oldMean_entry (hk : k ≤ endIndex) (X : TangentV) (x : PT) {Y : ℝ}
    (ht : Even.Capped ν₀ 128 (d.current hk hk X) Y) :
    ‖Reading.report (d.site hk).positive (d.oldMean hk X) x‖ ≤
      (load₀).D k X + Real.sqrt ((ν₀).real ((h₀).safe (level s N θ k))ᶜ) *
        (Reading.report_bound.choose * (d.site hk).S * Y) := by
  let a := d.site hk
  let T := d.current hk hk X
  let p := s.scheduled d.fit d.small hk
  have he := d.entry_128 hk X x
  have hu : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have hc := Reading.report_bound.choose_spec.1
  have ha := a.positive
  have hh : Even.Capped ν₀ 128 (d.sampleEntry hk X x) (Reading.report_bound.choose*a.S*Y) :=
    ht.weighted (by positivity) (.of_forall fun z =>
      Reading.report_bound.choose_spec.2 ha hu (T z) x)
  have hm := hh.safe_mean ((h₀).safe_meas p.bound) he
  by_cases hi : Integrable T ν₀
  · change ‖p.cubeEntry (h₀) (∫ b, T b ∂ν₀) x‖ ≤ _
    rw [p.cubeEntry_mean (h₀) _ hi]
    exact hm
  change ‖Reading.report a.positive (∫ b, T b ∂ν₀) x‖ ≤ _
  rw [integral_undef hi]
  simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
    inner_zero_right,mul_zero,norm_zero]
  exact (norm_nonneg _).trans hm

private theorem center_leak {a t r z p y : ℝ} (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : p ≤ Real.exp (-(r+54)*t))
    (hf : a ≤ Real.exp (13*t)*y) (hg : z ≤ Real.exp (13*t)*y) :
    p * (Real.exp ((r+11)*t)*a + Real.exp ((r+39)*t)*z) ≤ Real.exp (-t)*y := by
  have hh : 0 ≤ t := zero_le_one.trans ht
  have hm : Real.exp ((r+11)*t) ≤ Real.exp ((r+39)*t) :=
    Real.exp_le_exp.mpr (by linarith only [hh])
  refine (mul_le_mul hc (add_le_add (mul_le_mul hm hf ha (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le)) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [←two_mul,←mul_assoc (Real.exp ((r+39)*t)),←Real.exp_add]
  have h₂ : 2 ≤ Real.exp t := by linarith only [ht,Real.add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (by positivity)) (Real.exp_pos _).le).trans_eq ?_
  rw [←mul_assoc, ←mul_assoc, ←Real.exp_add, ←Real.exp_add]
  ring_nf


/-- The arithmetic expectation at the target, with no restriction to
the good set in the centering operation. -/
theorem oldMean_bound (hk : k ≤ endIndex) (X : TangentV) (hr : d.Retention)
    (hs : d.SafeCost) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hc : scaling w A (r₀) X ≤ Real.exp (13*A)*H) (x : PT) :
    ‖Reading.report (d.site hk).positive (d.oldMean hk X) x‖ ≤
      (load₀).D k X + Real.exp (-A)*H := by
  let p := s.scheduled d.fit d.small hk
  let v := forward (r₀) w.2.1.2.1 X
  let σ := scaling w A (r₀) X
  let B := Real.exp ((historyExponent m+39)*A)*σ
  have ha : 1 ≤ A := by linarith only [s.large]
  have hσ : 0 ≤ σ := (Shot.factor_pos _ _ _ _).le
  have ht := d.current_128 hk hk X (hr.jet X _ p.bound) (hr.motion X hk _ p.bound)
  refine (d.oldMean_entry hk X x ht).trans (add_le_add le_rfl ?_)
  refine le_trans (b:=d.penalty k * ((kineticCost s +
    Real.exp ((historyExponent m+10)*A))*‖v‖ + B)) (le_of_eq ?_) ?_
  · have hb := (d.site hk).positive
    unfold penalty
    simp only [B,σ,v]
    rw [mul_assoc (Real.sqrt _)]
    congr 1
    rw [←mul_assoc,mul_assoc Reading.report_bound.choose (d.site hk).S,mul_div_cancel₀ _ hb.ne']
    ring
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hr.first (norm_nonneg v)) le_rfl) (d.penalty_nn k)).trans ?_
  exact center_leak ha (norm_nonneg _) hh hσ (d.penalty_bound _ hr.report (hs _ hk)) hv hc

end Board
end Gauge
end Critical.Shield.Method.Vary
