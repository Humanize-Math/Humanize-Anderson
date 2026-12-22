import Critical.AnnulusFreeTrialFactor
import Critical.AnnulusFreeTrialReports
import Critical.AnnulusFreeRareGather
import Critical.AnnulusFreeMaterialFits
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTrialMoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusTrialMoveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusTrialMoveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusTrialMoveVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

open Shot.Backheat Room

theorem trial_move (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m) (K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (hd : DecisionJets W φ m B) (c : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ 1/100000000) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, RareVolume N →
    ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A →
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
      (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) →
      d.SafeCost → d.Certified → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ x : TangentV,
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let X := Tangent.Match.trial a b d₀.g x
      let H := d.request d₀ e.size x X j
      0 < H → d.Scalable X H c →
      d.physicalReadings.D j X ≤ readingLimit A*‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ →
      (∀ i, j-(pdepth θ 32+1) ≤ i → i ≤ j → d.PulseSlope i (frozenExponent q m.H K)) →
      d.room.self_of_nhds.Activation (level s N θ j) (Real.exp (-A/50)) →
      (∀ k, k+1 = j → d.GreenReadings X k (N^(1/100:ℝ)*H) (greenChoice q).κ) →
      ∀ {D : ℕ} {c' : ℝ}, d.ShelterMeasures hj X H D c' → d.RemoteAlarm hj X H →
      d.RemoteStep hj X H → (∀ hj' : j < Tangent.Radii.count N A θ, w.2.1.2.1/4 ≤ |d.rowDen hj'|) →
      (∃ v : FreeSum.View (Tangent.Radii.order N A θ j) N θ, v.old = (d.site hj.le).S ∧
        ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, d.Patterns hj v t w.2.1.2.1 κ Y) →
      ∀ x : PT, eLpNorm (d.moved hj X x) 128 (d.pointLaw (j+1)) ≤
        ENNReal.ofReal (d.propagationCost X j w.2.1.2.1 + reserve N H) := by
  filter_upwards [trial_reports W φ m hB family.profiles K hloc hh c hθ,
    eventually_ge_atTop (1:ℝ)] with M hrep hM
  filter_upwards [hrep,fresh_rows W φ m B hloc hd θ,
    sampling_budget β hθ (hθ'.trans (by norm_num))
      (show 0 < 256*(1+|M|) by positivity), FreeSum.shortage M hθ,
    FreeSum.aperture_price hθ (show 0 < 256*(1+|M|) by positivity),
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually
      (eventually_ge_atTop FreeSum.normalPrice),
    eventually_ge_atTop (14688:ℝ),eventually_ge_atTop FreeSum.normal256,eventually_ge_atTop Turn.stop,
    eventually_ge_atTop Reading.report_bound.choose,eventually_ge_atTop View.bufferConstant,
    row_budget W φ m B,retention W φ m B hh,charged_moment W φ m B hh,
    (Real.tendsto_exp_div_pow_atTop 260).eventually (eventually_ge_atTop (4:ℝ))]
    with N hp hf hbudget hshort hpallet hnoise hN hσ hτ hread hbuffer hfund hret hhigh hlarge
  intro hvol A C J w s d hs hw he hrare hsc hcert hw₁ j hj h hg hq a b ha hb' x e d₀ X H hH
    hv hD' hx hact hprev D c' hpair hal hstep hden hpat u
  let V := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hfwd : ‖V‖ ≤ Real.exp (13*A)*H := d.trial_request h hg hq ha hb' x hj.le
  have hσ₀ := d.trial_factor h hg hq ha hb' x hj.le hH.le
  have hD : d.physicalReadings.D j X ≤ H := by
    simpa only [pow_zero,one_mul] using d.nearby_charge h hg hq x X hj.le (r:=0)
      (k:=j) (by omega) le_rfl
  let T := min H (readingLimit A*‖V‖)
  obtain ⟨hT,hvT⟩ := trial_clip_size s.pos.le hH.le hfwd
  have hwide : T ≤ N*T := le_mul_of_one_le_left hT h.ready.large
  have hDT : d.physicalReadings.D j X ≤ T := le_min hD hD'
  have hratio : V = 0 ∨ T ≤ readingLimit A*‖V‖ := Or.inr (min_le_right _ _)
  have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have hga : 1 ≤ w.2.1.2.1*A := by rw [mul_comm]; exact d.origin_lower hw
  have hlarge' : 4*N^260 ≤ Real.exp N :=
    (le_div_iff₀ (pow_pos (zero_lt_one.trans_le h.ready.large) 260)).mp hlarge
  have hprice := hfund d hw
  have hlog := (Real.le_log_iff_exp_le (zero_lt_one.trans_le h.ready.large)).mpr hprice.2.2
  have hhi := hhigh d hw₀ hw₁ X hfwd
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
  obtain ⟨hn,ht,ho⟩ := hp d hd hs hw hj hsc hcert hw₁ h hg hq ha hb' x hH hv hx hact hprev hpair hal
  obtain ⟨houter,hroot⟩ := hf d hs hw hw₁ h hprice.1 hr hlog hsmall hl hrare hj
    hhi hfwd hσ₀ family.moving hlarge' ho
  exact d.mature_move hlarge' hT hwide hT hDT hvT (hhigh d hw₀ hw₁ X hvT)
    hratio hvol hord
    (d.preserved_safe family.moving _ he) h family.moving hr hsc
    (by linarith only [hN]) hH.le hfwd hshort hnoise hg hga
    (by linarith only [hθ']) hD hprice hread hlog hM
    ((Real.le_norm_self _).trans hw₁) hθ' hbudget hθ hpallet hden hσ hτ hhi hrare
    hj hn ht houter hroot hstep hN hbuffer hpat (hcert _ hj.le) u

end Board
end Gauge
end Critical.Shield.Method.Vary
