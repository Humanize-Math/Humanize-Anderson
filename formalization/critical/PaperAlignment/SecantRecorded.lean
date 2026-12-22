import PaperAlignment.SecantBoard
import PaperAlignment.SecantCovarianceSpeed

import Critical.TransitBoardSpeed

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantRecordedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice

variable {θ S U V : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
namespace FlatBoard
variable (b₀ : FlatBoard h θ S) (ρ : Regime C L θ) (hg : 0 < (f r).2.1)
    (hq : (f r).2.1^2 * L ≤ 64)

def SecantData (e : State) (Q σ : ℝ) : Prop :=
  let d := b₀.tape ρ hg hq
  let X := fixedColumn d.start (f r).2.1 e
  let H := b₀.recordedHeight ρ hg hq X (1601*(Q*σ))
  1 ≤ (f r).2.1 * Real.sqrt L ∧ 0 ≤ H ∧ ‖e.2.2‖ ≤ σ ∧
  |e.1| * d.start^2 ≤ H ∧ |2*(f r).2.1*e.2.1| ≤ H/L ∧
  ‖((0,e,0):Input)‖ ≤ Real.exp (4*L)*H ∧
  ∀ i ≤ b₀.grid.part.count, d.depth i X ≤ ENNReal.ofReal H

theorem secant_data {a : Coordinates.Kinetic}
    (hn : 1 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hx : Trajectory.Body.Safe β J L (f r)) (hs : 0 < σ)
    (hm : |σ⁻¹*l| ≤ 800/Real.sqrt N) (ha : ‖a‖ ≤ 1)
    (hQ : 1 ≤ Q) (hc : 25600 ≤ 1601*Q) :
    b₀.SecantData ρ hg hq (arcDirection f r l (σ • a)) Q σ := by
  let d := b₀.tape ρ hg hq
  let e := arcDirection f r l (σ • a)
  let X := fixedColumn d.start (f r).2.1 e
  let H := b₀.recordedHeight ρ hg hq X (1601*(Q*σ))
  have hh := b₀.recorded_large ρ hg hq X (1601*(Q*σ))
  change 1601*(Q*σ) + |-e.1*d.start^2| ≤ H at hh
  have hp := zero_lt_one.trans_le hn
  have hz : 1601*(Q*σ) ≤ H := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  have hv := secant_velocity_price (f := f) (r := r) hn hs (show (1:ℝ) ≤ 1 from le_rfl) hm ha
  rw [one_mul] at hv
  refine ⟨one_le_two.trans (Real.two_le_pi.trans hx.strength.1),le_trans (by positivity) hz,
    ?_,?_,?_,stationary_norm (hp.le.trans hl) d.length hQ hs.le hv hh,?_⟩
  · change ‖σ • a‖ ≤ σ
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le ha
  · rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg d.start)] at hh
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 1601*(Q*σ))).trans hh
  · exact (secant_covariance_speed hp hl hu hg hq hs hm hc).trans
      (div_le_div_of_nonneg_right hz (hp.le.trans hl))
  exact b₀.recorded_depth ρ hg hq X (by positivity)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
