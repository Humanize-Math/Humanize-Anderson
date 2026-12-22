import PaperAlignment.PowerLensCenter
import PaperAlignment.PowerLensMature
import PaperAlignment.PowerCrudeFreeData
import Critical.AnnulusFreeTrialFactor
import Critical.AnnulusFreeGround
import Critical.TransitArcGreenRemoteRates
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensRelayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Even.Pieces
open scoped Classical

/-- Only the incoming separation and local approximation estimates refer to
the new input. The geometric estimates were obtained on the common grid. -/
theorem lens_relay_move (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m) (K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/100000000) {δ : ℝ} (hδ : 0 < δ) (huδ : δ ≤ 1) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop,
    ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A →
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
      d.SourceGrid → Regime C N θ → 0 < w.2.1.2.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H : ℝ}, 0 ≤ H →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
        Shot.factor A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≤ Real.exp (8*A)*H) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        d.physicalReadings.D j X ≤ H →
        d.NearReports hj X H → d.TightReports hj X H → d.OffAxis hj X H →
      ∀ x : PT, Bound ν₀ 128 (d.shortCentered hδ hj X x)
        (shortCost δ*(2*(d.propagationCost X j w.2.1.2.1 + reserve N H + Real.exp (-2*A)*H))) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with M hM
  filter_upwards [FreeSum.rare_volume,fresh_rows W φ m B hloc (sensor_jets W φ m B) θ,
    green_remote_steps W φ m B M hθ (hθ'.trans (by norm_num)) hM,
    eventually_ge_atTop (8*((2+1)+B+1)+2),
    sampling_budget β hθ (hθ'.trans (by norm_num))
      (show 0 < 256*(1+|M|) by positivity), FreeSum.shortage M hθ,
    FreeSum.aperture_price hθ (show 0 < 256*(1+|M|) by positivity),
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually
      (eventually_ge_atTop FreeSum.normalPrice),
    eventually_ge_atTop (14688:ℝ),eventually_ge_atTop FreeSum.normal256,eventually_ge_atTop Turn.stop,
    eventually_ge_atTop Reading.report_bound.choose,eventually_ge_atTop View.bufferConstant,
    row_budget W φ m B,retention W φ m B hh,charged_moment W φ m B hh,
    eventually_ge_atTop (View.columnMass*(4/β^2)),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop (4/δ)),
    (Real.tendsto_exp_div_pow_atTop 260).eventually (eventually_ge_atTop (4:ℝ))]
    with N hvol hf hremote hB' hbudget hshort hpallet hnoise hN hσ hτ hread hbuffer hfund hret hhigh hcost hlargeδ hlarge
  intro A C J w s d hw he hdata h hg hw₁ X H hH hv hσ₀ j hj hD hn ht ho x
  have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have hga : 1 ≤ w.2.1.2.1*A := by rw [mul_comm]; exact d.origin_lower hw
  have hlarge' : 4*N^260 ≤ Real.exp N :=
    (le_div_iff₀ (pow_pos (zero_lt_one.trans_le h.ready.large) 260)).mp hlarge
  have hprice := hfund d hw
  have hlog := (Real.le_log_iff_exp_le (zero_lt_one.trans_le h.ready.large)).mpr hprice.2.2
  have hhi := hhigh d hw₀ hw₁ X hv
  have hr := hret d hw₀ hw₁
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=allowance N θ)
      (by linarith only [hshort.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold allowance
    exact (Real.rpow_le_rpow_of_exponent_le hshort.large
      (by linarith only [hθ'] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  have hl : M*Real.log N ≤ N := by
    refine le_trans ?_ hsmall
    unfold cellPrice
    have hu := abs_nonneg (M*Real.log N)
    refine le_trans ?_ (le_self_pow₀ (by linarith only [hu]) (by decide : (4:ℕ) ≠ 0))
    linarith only [hu,le_abs_self (M*Real.log N)]
  have hord : (Tangent.Radii.order N A θ j : ℝ) ≤ Real.exp (2*A) :=
    (d.fit.order_high hlog hj).trans (Real.exp_le_exp.mpr (by linarith only [hN,d.fit.low]))
  have hstep := hremote d hj hw hg (hdata.certified _ hj.le) hr hdata.safe
    hH hD hv hσ₀ (hdata.patterns _ hj)
  have hden := fun hj' : j < Tangent.Radii.count N A θ =>
    d.rowDen_estimate hj' (hdata.certified _ hj'.le)
  obtain ⟨houter,hroot⟩ := hf d d.sensor_signals hw hw₁ h hprice.1 hr hlog hsmall hl hdata.rare hj
    hhi hv hσ₀ family.moving hlarge' ho
  let V := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  let T := min H (readingLimit A*‖V‖)
  obtain ⟨hT,hvT⟩ := trial_clip_size s.pos.le hH hv
  have hwide : T ≤ N*T := le_mul_of_one_le_left hT h.ready.large
  have hDT : d.physicalReadings.D j X ≤ T := le_min hD (hdata.readings X j hj.le)
  have hratio : V=0 ∨ T ≤ readingLimit A*‖V‖ := Or.inr (min_le_right _ _)
  have hhiT := hhigh d hw₀ hw₁ X hvT
  have hs₀ : 4 ≤ δ*N^θ := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hlargeδ
  have hc := d.lens_mature_move hlarge' hT hwide hT hDT hvT hhiT hratio hvol hord
    (d.preserved_safe family.moving _ he) h family.moving hr hdata.safe
    (by linarith only [hN]) hH hv hshort hnoise hg hga
    (by linarith only [hθ']) hD hprice hread hlog hM
    ((Real.le_norm_self _).trans hw₁) hθ' hbudget hθ hpallet hden hσ hτ hhi hdata.rare
    hj hn ht houter hroot hstep hN hbuffer (hdata.patterns _ hj) (hdata.certified _ hj.le) x hδ huδ hs₀
  have hpos : 0 ≤ d.propagationCost X j w.2.1.2.1 + reserve N H := by
    have hu := (d.reading_nonnegative X j hj.le).1
    have hh := zero_lt_one.trans d.fit.positive
    unfold propagationCost reserve
    positivity
  have hfull := d.weighted_full hj X x hδ huδ hs₀ (hcost.trans d.fit.low) hbudget.kernel.2 hr hhi hv
    ((show 96 ≤ N by linarith only [hN]).trans d.fit.low)
    (hB'.trans d.fit.low) he hdata.rare hpos hc
  rw [two_mul]
  exact d.short_center_bound hδ hj X x hfull

end Board
end Gauge
end Critical.Shield.Method.Vary
end
