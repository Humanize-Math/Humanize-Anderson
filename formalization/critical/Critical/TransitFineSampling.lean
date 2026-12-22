import Critical.TransitFineTerms
import Critical.TransitFineFollow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineSamplingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

namespace Slice

structure Balance (s : Gauge W φ m B A) (K : ℝ) : Prop where
  large : 8*(2+1+B+1)+2 ≤ A
  account : s.Account (Real.exp (2*A))
  gain : annularGain A 16 ≤ Real.exp (13*A)
  source : ∀ {w : Input} (h : s.Room w), (∀ᶠ u in 𝓝 w, s.Room u) → A ≤ -w.1 →
    Even.Bound ν₀ 32 h.firstWeight (Real.exp (9*A))
  moving : ∀ {w : Input} (h : s.Room w), A ≤ -w.1 → ∀ l j, j ≤ s.grid.k →
    (Room.motionBudget s:ℝ)*‖h.combined (coord l) j‖ ≤ (β/2)^2*Shot.speed m A
  cost : ∀ v, Slice.charge m A K v ≤ levelBudget β A v

theorem balance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) :
    ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, Balance s K := by
  filter_upwards [eventually_ge_atTop (8*(2+1+B+1)+2),Gauge.account W φ m B,
    annularGain_large 16,Room.weight_high (by decide : (0:ℕ) < 32) W φ m B,
    Room.coord_small (W:=W) (B:=B) φ m,eventually_ge_atTop (4*φ.radius),
    refund m K] with A ha hc hg hw hd hf hr s
  refine ⟨ha,hc s,hg,fun h hh hl => hw h hh (by linarith only [s.pos,hl]),?_,hr⟩
  intro w h hl
  refine hd h ?_
  have hu : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
  linarith only [hf,hl,Real.add_one_le_exp (-w.1),s.pos]

end Slice

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ

open Shot.Sparse


theorem combined_bound (h : t.Room w) (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (hj : j ≤ t.grid.k) (hk : k ≤ endIndex) (X : TangentV) {K : ℝ}
    (hc : Slice.Balance t K) (hl : A ≤ -w.1) (hg : ‖w.2.1.2.1‖ ≤ 1)
    {v : Input} (hv : ‖v‖ ≤ Real.exp (8*A)) :
    Even.Bound ((ν₀).restrict (h.safe j)) 32 (Shot.Sparse.velocity h v (d.follow h hk X) j)
      (2*Slice.raw r A) := by
  have hh := h.history_bound hw hj hv hg (hc.source h hw hl)
  have he := d.follow_bound h hj hk X (hc.moving h hl _ _ hj) hc.gain
  refine (hh.add he (by decide)).mono ?_
  rw [two_mul,Slice.raw]
  exact add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith only) s.pos.le)) le_rfl

/-- Only heat-compressed resolvents are sampled. The field and bare sandwich
operator appearing in an intermediate error estimate are controlled internally. -/
theorem compressed_ticks (h : t.Room w) (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (hk : k ≤ endIndex) (X : TangentV) {K : ℝ} {a₀ : ℕ}
    (hc : Slice.Balance t K) (hl : A ≤ -w.1) (hg : ‖w.2.1.2.1‖ ≤ 1)
    {v : Input} (hv : ‖v‖ ≤ Real.exp (8*A)) :
    let V := Shot.Sparse.velocity h v (d.follow h hk X)
    (∀ n : ℕ, (n:ℝ) ≤ Slice.stations r K →
      let i := a₀ + n*Slice.width r K A
      i < j → ∀ hi : i < t.grid.k, eLpNorm (h.compressed hi v V) 32
        ((ν₀).restrict (h.safe j)) ≤ ENNReal.ofReal (Slice.thermalBudget b A v)) →
    h.Measured v V a₀ j K := by
  intro V ht n hn i hi hu
  have hh := d.combined_bound h hw hu.le hk X hc hl hg hv
  have hf := hh.mono_measure (Measure.restrict_mono (h.heat_safe hi.le) le_rfl)
  exact (h.bill_price hu v V hc.account hc.large hv hf (ht n hn hi hu)).mono (hc.cost v)

end Board
end Gauge
end Critical.Shield.Method.Vary
