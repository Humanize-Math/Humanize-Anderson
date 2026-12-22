import Critical.TransitArcGreenRowPanel
import Critical.TransitArcGreenLive
import Critical.AnnulusFreeGradientMatchedView
import Critical.AnnulusFreeCompensation
import Critical.AnnulusFreeShortage
import Critical.AnnulusBallTrialSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenLiveRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance arcGreenLiveRatesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenLiveRatesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


local notation "Q₀" => allowance N θ
open Even
variable {κ Y : ℝ}


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem palette_squared {θ c : ℝ} (ht : 0 < θ) (hc : 0 < c) :
    ∀ᶠ N in atTop, FreeSum.colours (FreeSum.depth N c)^2 ≤ FreeSum.allowance N θ := by
  filter_upwards [eventual_clearance (show 0 < θ/2 by positivity) hc] with N h
  let L := ⌈N^(θ/2/2)/3⌉₊
  have hp := h (L:=L) (Nat.le_ceil _) (le_refl (4*L))
  refine (pow_le_pow_left₀ (colours_nn _) hp.palette 2).trans_eq ?_
  unfold FreeSum.allowance
  rw [← Real.rpow_mul_natCast hp.positive.le]
  congr 1; push_cast; ring

theorem green_old_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ)
    (hθ : 0 < θ) (hu : θ ≤ 1) (hM : 1 ≤ M) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ)
      {X : TangentV} {H : ℝ}, w ∈ Plate β J A → Regime C N θ →
      0 < w.2.1.2.1 → d.Calibrated hj.le → d.Retention → d.SafeCost →
      0 ≤ H → d.physicalReadings.D j X ≤ H →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      d.PointPatterns hj w.2.1.2.1 → ∀ p : PT,
      Bound (d.pointLaw (j+1)) 128
        (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p)
          (10*H) := by
  have hc : 0 < 256*(1+|M|) := by positivity
  filter_upwards [row_budget W φ m B,shortage M hθ,annular_powers hθ hc,
    eventual_clearance hθ hc,palette_squared hθ hc,
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually
      (eventually_ge_atTop normalPrice),eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop normal256,eventually_ge_atTop Turn.stop,
    eventually_ge_atTop Reading.report_bound.choose] with N hb hq hp hwindow hk hw hn hσ hτ h₁
  intro A C J w s d j hj X H hP hr hg hcal hret hs hH hD hf ha
  have hd : w.2.1.2.1/4 ≤ |d.rowDen hj| := by
    unfold rowDen
    rw [hcal.1]
    exact hcal.2.1.trans (neg_le_abs _)
  have hx : 1 ≤ w.2.1.2.1*A := by rw [mul_comm];exact d.origin_lower hP
  letI := d.slice_pos hj
  obtain ⟨v,hv,ha⟩ := ha
  exact d.green_old_from_patterns hj hr hv (hb d hP).1 h₁ hq hθ.le hu hg hM
    (hwindow hp.2.2.2.2.1 (d.slice_order hj)) hk hd hH hD hret hs hn hp.1 hf hw hx hσ hτ ha

theorem panel_from_patterns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ)
    (hθ : 0 < θ) (hu : θ ≤ 1) (hM : 1 ≤ M) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      w ∈ Plate β J A → Regime C N θ → 0 < w.2.1.2.1 →
      d.PointPatterns hj w.2.1.2.1 → d.RowPanel hj := by
  filter_upwards [green_old_rows W φ m B M hθ hu hM] with N h
  intro A C J w s d j hj hP hr hg hraw hcal hret hs H X hH hD hf
  exact h d hj hP hr hg hcal hret hs hH hD hf hraw

end Board
end Gauge
end Critical.Shield.Method.Vary
