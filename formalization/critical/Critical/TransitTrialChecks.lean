import Critical.TransitArcGreenVerifyRows
import Critical.TransitTrialNear
import Critical.TransitTrialRestarts
import Critical.SpatialRestartOld
import Critical.AnnulusEvenRequest

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTrialChecksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1130000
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

local instance arcTrialChecksSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcTrialChecksBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)
local notation "ε₀" => Real.exp (-16*A)
variable {G : ℝ} {r : ℕ} {χ : ℝ}

variable {e : ℕ}


open Alarm.OffBall

theorem SensorSetup.trial_checks {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ →
    ∃ r o : ℕ, ∀ᶠ N in atTop,
    ∀ {A C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SensorLine → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ h : Regime C N θ, d.SafeCost →
      (∀ k, ∀ hk : k ≤ Tangent.Radii.count N A θ, d.RowSource hk 3) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) (E : Set (ℕ → Ω)),
      ∀ (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 → ∀ x : TangentV,
      let e := h.geometry d.fit hg hq
      let p := e.budget h.ready
      let X := Tangent.Match.trial a b p.g x
      let H := d.request p e.size x X j
      d.GreenChecks hj X r (4*(r+2)+3) o H (frozenExponent q m.H K+100) E := by
  have hu : 0 ≤ u := by linarith only [h.large,historyExponent_nonneg m]
  have hs := stopped_survey W φ m hB family hu hcover h.spatial h.restart hT hh hδ hβ hg
  let η := max 0 (frozenExponent q m.H K) + 26
  have hη₀ : 0 ≤ η := add_nonneg (le_max_left _ _) (by norm_num)
  have he₀ : historyExponent m+87 ≤ η := by
    unfold η
    linarith only [frozenExponent_history m K,le_max_right 0 (frozenExponent q m.H K)]
  obtain ⟨C₀,_,hwindow₀⟩ := (frozen_window W φ q.setup.pos B zero_lt_one K hη₀).choose_spec
    (q:=q) rfl (m:=m) ((le_max_left _ _).trans h.width) h.localized family
  have hwin := pulse_old W φ m hB K h.localized family hT hh hδ hβ hg hd
    hcover he₀ ⟨C₀,hwindow₀⟩
  have hready := slot_ready W φ m hB K h.localized family hT hh hδ hβ hg hd hcover
  filter_upwards [hs,hwin,hready] with R hs hwin hready
  filter_upwards [hs,hwin,hready] with J hs hwin hready
  obtain ⟨n,_,χ,_,hv⟩ := hs
  intro θ M hθ
  let b := ⌈2/θ⌉₊
  let lag := pointLag θ n b
  let f := slotOfferWidth θ n b + slotDepth θ n b + 4*lag+3
  let width := f+2+2*(4*n)
  let r := restartPower θ n b width + 1 + lag + pointPower width n lag + 4
  have ht : 2 ≤ θ*b := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have hf : 4*lag+3 ≤ width := by unfold width f;omega
  refine ⟨r,width,?_⟩
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 ((hv f).and (hwindow₀ width n))
  filter_upwards [hwin M θ n b ht f, trial_restarts W φ m B M θ hh, eventually_ge_atTop A₀,
    hready M θ,trial_near W φ m B M θ width n b he₀ ht hf,
    green_points W φ m B M θ,scheduled_distant W φ m B h.localized 17,
    eventually_ge_atTop (Room.startFactor B)]
    with N hw₀ hres hn hready hnear hp hfar hstart
  intro A C w s d hsig hline hw ht' hg' hr hsc hrow j hj E hg₁ hq a' b' ha hb x e p₀ X H hx l hy a₁
  have hH : 0 ≤ H := d.request_pos p₀
    (mul_nonneg hg₁.le (Real.rpow_nonneg (zero_le_one.trans hr.ready.large) _)) x X hj.le
  have hv : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H :=
    d.trial_request hr hg₁ hq ha hb x hj.le
  have hprior {r : ℕ} (i : ℕ) (hi : j-r ≤ i) (hi' : i ≤ j) :
      d.physicalReadings.D i X ≤ A^r * H :=
    d.nearby_charge hr hg₁ hq x X hj.le hi hi'
  have hl := d.level_inside hr hj
  obtain ⟨hsv,hwindow⟩ := h₀' A (hn.trans d.fit.low)
  have hrep := (hsv d hsig hw ht' (k:=j+1) hj).1
  let u' := frozenExponent q m.H K+115
  have h₁ : historyExponent m+61 ≤ u' := by
    unfold u'
    linarith only [frozenExponent_history m K]
  have h₂ : u' ≤ u := by unfold u';linarith only [h.large']
  have hnoise (k : ℕ) (hk : k ≤ Tangent.Radii.count N A θ) : d.NoiseAgrees k :=
    (hd d.room.self_of_nhds (s.scheduled d.fit d.small hk).bound).2.2 _
  constructor
  · have hold := hw₀ d hsig hline hw ht' hr hg₁ hq ha hb x hj hl hy
      (by unfold f;omega) (by unfold f;omega)
      (by unfold r;omega : restartPower θ n b width + 1 ≤ r) h₁
      (by linarith only [frozenExponent_history m K]) (d.frozen_smaller hrep h₂)
    have hrows : d.SourceRows j 3 := fun k _ _ hk => ⟨hnoise k hk.le,hrow k hk.le⟩
    have he' := hres d hj hw hg' hr hsc hH hv (hprior (r:=r)) hx hrows
      (by omega : r+4 ≤ 4*(r+2)+3) (by unfold r;omega) h₁ hold
    rw [show u'-15 = frozenExponent q m.H K+100 by unfold u';ring] at he'
    exact he'
  have hg₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have hready := hready d hsig hw ht' hg' hr X
  have hlate : lag ≤ j := d.slot_late hr hj hl (hstart.trans d.fit.low) hy hf
  obtain ⟨ε,D,κ,L,he,hp'⟩ := hwindow s
  intro p
  have hpt {k : ℕ} (hk : j ≤ k) (hkj : k ≤ j+1) :
      d.OldMajor (hkj.trans hj) (k:=j+1) hj X (j-r) p
        (sensorRadius s l) a₁ (Real.exp ((frozenExponent q m.H K+100)*A)) E := by
    by_cases hclose : dist p.1 p.2 ≤ A^2*Tangent.Radii.radius N A θ k
    · have h₃ := hnear d hj hl hk hkj hr hlate (by unfold r;omega : lag ≤ r)
        (by unfold r lag;omega) hline hsig he hp' hrep.compact hH (hprior (r:=lag)) hready p hclose
      refine d.point_paid hr (hkj.trans hj) hj hkj (by omega) p hready.1
        hrep.measurable (hrep.tail.trans (Real.exp_le_exp.mpr ?_)) h₃ (Real.exp_le_exp.mpr ?_)
      · linarith only [mul_le_mul_of_nonneg_right (frozenExponent_history m K) s.pos.le,s.pos]
      · linarith only [mul_le_mul_of_nonneg_right (frozenExponent_history m K) s.pos.le,s.pos]
    have hσ : 0 < scaling w A (Tangent.Radii.radius N A θ 0) X := Shot.factor_pos _ _ _ _
    have hA := s.pos
    exact d.point_remote hr (hkj.trans hj) hj hkj (by omega) p (by unfold a₁;positivity)
      (Real.exp_pos _).le (hfar d hsig hg₀ hg' hr (hkj.trans hj) X p (lt_of_not_ge hclose))
  exact hp d hj hw hr (by omega : 3+1 ≤ 4*(r+2)+3) ⟨hnoise _ hj.le,hrow _ hj.le⟩
    ⟨hnoise _ hj,hrow _ hj⟩ p (hpt le_rfl (Nat.le_succ j)) (hpt (Nat.le_succ j) le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
