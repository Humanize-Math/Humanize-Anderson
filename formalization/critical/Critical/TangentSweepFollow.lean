import Critical.TransitFineSampling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepFollowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem sweep_follow (h : t.Room w) (hj : j ≤ t.grid.k)
    (hk : k ≤ endIndex) (X : TangentV)
    (hc : (Room.motionBudget t:ℝ)*‖h.combined (coord ((last)+1)) j‖ ≤ (b/2)^2*Shot.speed r A)
    (ha : annularGain A 64 ≤ Real.exp (13*A)) :
    Even.Bound ((ν₀).restrict (h.safe j)) 128 (d.follow h hk X j)
      (Real.exp ((historyExponent r+39)*A)) := by
  let u := d.motion hk X
  let c := scan (d.walk X k) N θ k
  have he : Even.Bound ν₀ 128 (u.perturb.average (u.offset : Measure UnitTorus))
      (annularGain A 64*Real.exp (10*A)) :=
    c.average_even W ((h₀).channels (last)) (ρ:=(u.offset:Measure UnitTorus))
      (u.pairs.stencil (last)) (by decide : (64:ℕ) ≠ 0) (Real.exp_pos _).le
      (fun i ζ => d.row_ceiling X k i.1.1 (place i ζ))
  have hv : (b/2)^2 * Shot.speed r A ≤ Real.exp ((historyExponent r+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [a.setup.short,a.beta])
  have ht := he.mono_measure (Measure.restrict_le_self (s:=h.safe j))
  refine (ht.weighted (Real.exp_pos ((historyExponent r+16)*A)).le
    (h.derivative_meas (coord ((last)+1)) hj he.measured) ?_).mono ?_
  · refine .of_forall fun z => ?_
    exact ((h.jointRate (coord ((last)+1)) j z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        ((h.jointRate_bound (coord ((last)+1)) hj z).trans (hc.trans hv)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add,←Real.exp_add]
  ring_nf
theorem sweep_combined (h : t.Room w) (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (hj : j ≤ t.grid.k) (hk : k ≤ endIndex) (X : TangentV) {K : ℝ}
    (hc : Slice.Balance t K) (hl : A ≤ -w.1) (hg : ‖w.2.1.2.1‖ ≤ 1)
    {v : Input} (hv : ‖v‖ ≤ Real.exp (8*A))
    (hF : Even.Bound ν₀ 128 h.firstWeight (Real.exp (9*A)))
    (ha : annularGain A 64 ≤ Real.exp (13*A)) :
    Even.Bound ((ν₀).restrict (h.safe j)) 128 (Shot.Sparse.velocity h v (d.follow h hk X) j)
      (2*Slice.raw r A) := by
  have hh := h.history_bound hw hj hv hg hF
  have he := d.sweep_follow h hj hk X (hc.moving h hl _ _ hj) ha
  refine (hh.add he (by decide)).mono ?_
  rw [two_mul,Slice.raw]
  exact add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith only) s.pos.le)) le_rfl


end Board
end Gauge
end Critical.Shield.Method.Vary
