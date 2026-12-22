import Critical.TransitArcCellPatch
import Critical.TransitArcCellResolvent
import Critical.OriginReadTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellPlayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


local notation "Z₀" => Tape 0

theorem base_patch (i : Cutoff) (c : ℝ) (d : Modes.Kinetic)
    (hb : 0 < B) (hc : i.ε^2*|c-1| ≤ 3) :
    PatchPotential (base i B c d 0).V i.ε (B+3) := by
  let V (z : Z₀) := clampedPotential B i.strength i.ε (z 0) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
  have he (z : Z₀) : (base i B c d 0).V z = -torusMultiplication (V z) := rfl
  refine ⟨(base i B c d 0).meas,by positivity,?_,?_,?_⟩
  · intro z
    change i.ε^2 * ‖-initialEffectivePotential B i.strength i.ε (c-1) (z 0)‖ ≤ _
    rw [norm_neg]
    refine (mul_le_mul_of_nonneg_left (initialEffectivePotential_norm_le hb.le
      _ _ _) (sq_nonneg _)).trans ?_
    rw [mul_add,mul_div_cancel₀ _ (sq_pos_of_pos i.positive).ne']
    exact add_le_add le_rfl hc
  · intro z x r u hu
    rw [he,ContinuousLinearMap.neg_apply]
    filter_upwards [hu,torusMultiplication_coe (V z) u,
      Lp.coeFn_neg (torusMultiplication (V z) u)] with y hy hv hn h
    rw [hn,Pi.neg_apply,hv,hy h,mul_zero,neg_zero]
  intro z x R u hr hu
  let z' := Alarm.splice x (12*R) R z
  rw [he,he,ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply]
  apply congrArg Neg.neg
  apply Lp.ext
  filter_upwards [hu,torusMultiplication_coe (V z) u,torusMultiplication_coe (V z') u]
    with y hy h₁ h₂
  rw [h₁,h₂]
  by_cases hh : y ∈ Critical.Shield.testing (3*R) x
  · have hx : y ∈ Metric.closedBall x (12*R) :=
      Metric.mem_closedBall.mpr ((show dist y x ≤ 3*R from hh).trans (by linarith only [hr]))
    have h₃ : (z 0 y).re = (z' 0 y).re := Alarm.splice_inner hr z 0 y hx
    simp only [V,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,h₃]
  rw [hy hh,mul_zero,mul_zero]

namespace Room
variable {s} (h : s.Room (-N,x,0))

theorem first_patch : PatchPotential (h.play 0 0).V (Real.exp (-N)) (B+3) := by
  rw [← h.epsilon]
  apply base_patch h.data.i h.data.c h.data.kinetic (s.start 0).hb
  have hh : |x.1| ≤ 2*Real.exp (2*N) := by
    have hu := h.inside.mass
    simp only [neg_neg] at hu
    exact hu
  rw [h.point_eq.1,h.epsilon]
  have hu : |x.1-1| ≤ 3*Real.exp (2*N) := by
    have he := abs_sub x.1 1
    rw [abs_one] at he
    linarith only [he,hh,s.pos,Real.add_one_le_exp (2*N)]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by
    rw [sq,← Real.exp_add,mul_left_comm,← Real.exp_add,
      show -N + -N + 2*N = 0 by ring,Real.exp_zero,mul_one])

theorem first_secure (hk : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024) :
    Meter.Secure (h.play 0 0) (s.grid.t 0) a (s.grid.t 0/(β/2)) := by
  have hn : matrixCube h.data.G (β/1024) := by rw [h.point_eq.2.2]; exact Trajectory.Body.cube x hk
  have hb : β ≤ 1 := by linarith only [q.short]
  apply Meter.Safe.origin
  refine Meter.safe_of_lower (s.grid.pos _) q.beta hb s.step h.cube hn ha ?_
  intro z
  have hh := (h.replay_face (Nat.zero_le _) (s.grid.arc_left 0) z).2
  rw [s.grid.logPoint_time,min_eq_left (Nat.zero_le _)] at hh
  exact hh

theorem first_ready (z : Z₀) : Decay.Prepared ((h.play 0 0).V z) (Real.exp (-N)) 0 :=
  Decay.Prepared.locality (fun ψ => base_commutes h.data.i B h.data.c h.data.kinetic 0 z
    (unitTorusExponentialWeight ψ))

end Room
end Gauge
end Critical.Shield.Method.Vary
