import Critical.AnnulusBallResidual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallErrorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

theorem paused_error (ha : s.Account (Real.exp (2*A)))
    (hm : ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A)) (hk : k ≤ endIndex)
    (hi : i < level s N θ k) {p : ℕ} (hn : p ≠ 0) (hh : d.Higher X p H c) (η : ℝ) :
    ∃ (R Z : (ℕ → Ω) → ℝ), Measurable R ∧ (∀ z, 0 ≤ R z) ∧
      Even.Bound ν₀ p R (Real.exp ((c+25-η)*A)*H) ∧
      ∀ᵐ z ∂d.pointLaw k,
        (∀ r ≤ level s N θ k, ‖d.beforeFace hk X i z r‖ ≤ Z z) ∧
        ∀ l x, d.prePrice hk X l (hi.trans_le (s.scheduled d.fit d.small hk).bound)
          η (Z z) z x ≤
          (σ₀)*area s l i (d.earlyOperator hk X
            (hi.trans_le (s.scheduled d.fit d.small hk).bound) z) x + R z := by
  obtain ⟨Y,hY,hy,hb,hh'⟩ := d.paused_cost hk i hn hh
  have hc : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have he : ‖X.2.2.2‖ ≤ (E₀) := by
    let V := forward (r₀) w.2.1.2.1 X
    exact (norm_snd_le V.2.1.2).trans
      ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans hh.1)))
  have hh₀ := (norm_nonneg _).trans he
  let R z := Real.exp (-η*A)*(Real.exp (22*A)*((E₀)+Y z))
  refine ⟨R,fun z => Y z/(σ₀),measurable_const.mul (measurable_const.mul
    (measurable_const.add hY)),fun z => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (add_nonneg hh₀ (hy z))),?_,?_⟩
  · have hb' := ((Even.Bound.constant (Real.norm_of_nonneg hh₀).le).add hb hn)
    have hb'' := (hb'.scale (Real.exp (22*A))).scale (Real.exp (-η*A))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
      ←two_mul (E₀),←mul_assoc _ 2 (E₀)] at hb''
    have hp := nonneg_of_mul_nonneg_right hh₀ (Real.exp_pos _)
    refine hb''.mono ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (state_add_factor (c:=c) s.large hm hp) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
    ring_nf
  filter_upwards [hh'] with z hz
  refine ⟨fun r hr => (le_div_iff₀' hc).mpr (hz r hr),?_⟩
  intro l x
  unfold prePrice R
  dsimp only
  rw [mul_add,mul_left_comm (σ₀) (Real.exp _),mul_add (σ₀),mul_left_comm (σ₀) 2,
    mul_div_cancel₀ _ hc.ne']
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine le_trans (add_le_add ((d.paused_operator ha hk
    (hi.trans_le (s.scheduled d.fit d.small hk).bound) z).trans ?_) le_rfl)
    (state_price_factor s.large hh₀ (hy z))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) (hz i hi.le)) (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary

