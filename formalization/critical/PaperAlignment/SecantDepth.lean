import PaperAlignment.SecantNatural

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantDepthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : v.Room (-L,x,0)}
  {e : State} {U : ℝ} {d : FlatTape h Γ I} {z₀ : Bounds}

/-- The actual L¹²⁸ norms of the dimensionless tangent, before the next
motion is inserted. Keep the sum with the initial scaled mass on the left. -/
theorem FlatTape.Estimates.secant_depth (hr : d.Estimates z₀ C U e)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U) :
    let X := fixedColumn d.start x.2.1 e
    d.start^2 * |e.1| + ((d.rows z₀).series X).largest d.plan.J ≤ (2*d.plan.C+1)*(1601*U) ∧
    ∀ i ≤ d.plan.J, d.depth i X ≠ ⊤ ∧
      d.start^2 * |e.1| + (d.depth i X).toReal ≤ (2*d.plan.C+1)*(1601*U) := by
  let X := fixedColumn d.start x.2.1 e
  have ha : |X.2.1| = d.start^2*|e.1| := by
    change |-e.1*d.start^2| = _
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg d.start),mul_comm]
  have hg : 0 < x.2.1 := d.plan.coupling.trans_eq d.coupling
  have he : |X.2.2.1/d.plan.g| + ‖X.2.2.2‖ ≤ 1601*U := by
    rw [d.coupling]
    exact stationary_price hg e hv
  have hb : |X.2.1| + ((d.rows z₀).series X).largest d.plan.J ≤ (2*d.plan.C+1)*(1601*U) :=
    hr.walk.close_stationary hr.initial rfl he
  rw [ha] at hb
  refine ⟨hb,fun i hi => ⟨d.finite i X,?_⟩⟩
  exact (add_le_add le_rfl (((d.rows z₀).series X).le_largest hi)).trans hb

def secantNorm (M : ℝ) (p z : State) (k : ℕ) :=
  ‖GridLine.part k • (kinetic z-kinetic p)‖ + |GridLine.part k*(clock z-clock p)|/M

theorem secantNorm_eq (hL : 0 < L) (p z : State) (k : ℕ) :
    secantNorm L p z k = arcSize L p z k/L := by
  rw [secantNorm,arcSize,Secant.weight,add_div,mul_comm L,mul_div_cancel_right₀ _ hL.ne',add_comm]

theorem secantNorm_compare (hn : 0 < N) (hl : N ≤ L) (hu : L ≤ 2*N) (p z : State) (k : ℕ) :
    secantNorm L p z k ≤ arcSize N p z k/N ∧ arcSize N p z k/N ≤ 2 * secantNorm L p z k := by
  rw [← secantNorm_eq hn,secantNorm,secantNorm]
  constructor
  · exact add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hn hl)
  let a := |GridLine.part k * (clock z-clock p)|
  have hh : a/N ≤ 2*(a/L) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hn (hn.trans_le hl)]
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq (by ring)
  linarith only [hh,norm_nonneg (GridLine.part k • (kinetic z-kinetic p))]


end Gauge
end Critical.Shield.Method.Vary
