import Critical.TransitArcShortBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSidePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

def SidePrice (β N Z : ℝ) : Prop :=
  16*shiftMoment β N/Real.exp (β/2*N)+
    Real.exp (β/2*N)*((2*(Z*N+6)+1)^4*(2*Real.exp (-β*N)))+
    (Real.exp (-(β/2)*N))^2 ≤ Real.exp (β/4*N)/Real.exp (β/2*N)

theorem side_prices (hb : 0 < β) (hz : 0 < Z) : ∀ᶠ N in atTop, SidePrice β N Z := by
  have he := Real.tendsto_exp_atTop.comp
    ((tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop).const_mul_atTop
      (show 0 < β/32 by positivity))
  filter_upwards [he.eventually (eventually_ge_atTop 512),short_linear hb Z,
    eventually_gt_atTop (0:ℝ)] with N h₀ h₁ hn
  let A := shiftMoment β N
  change 512 ≤ A at h₀
  have ha : 1 ≤ A := le_trans (by norm_num) h₀
  have hp := zero_lt_one.trans_le ha
  have h₂ : Z*N ≤ A := h₁.trans (Real.exp_le_exp.mpr (by linarith only [mul_pos hb hn]))
  have h₃ : (2*(Z*N+6)+1)^4 ≤ (3*A)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [h₀,h₂]) _
  have hx : Real.exp (β/2*N)*Real.exp (-β*N)*Real.exp (β/2*N) = 1 := by
    rw [← Real.exp_add,← Real.exp_add,show β/2*N+ -β*N+β/2*N = 0 by ring,Real.exp_zero]
  have hy : (Real.exp (-(β/2)*N))^2*Real.exp (β/2*N) ≤ 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    linarith only [mul_pos hb hn]
  have h₄ : A^5 ≤ Real.exp (β/4*N) := by
    unfold A shiftMoment
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith only [mul_pos hb hn]
  have h₅ : A ≤ A^4 := by simpa only [pow_one] using
    (pow_le_pow_right₀ ha (by decide : 1 ≤ (4:ℕ)))
  unfold SidePrice
  rw [le_div_iff₀ (Real.exp_pos _),add_mul,add_mul,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  refine le_trans ?_ h₄
  have hh := congrArg (fun u => 2*(2*(Z*N+6)+1)^4*u) hx
  change 16*A+_+_ ≤ _
  dsimp only at hh
  linarith only [hh,hy,h₃,h₅,one_le_pow₀ (n:=4) ha,
    mul_le_mul_of_nonneg_right h₀ (show 0 ≤ A^4 by positivity)]

end Gauge
end Critical.Shield.Method.Vary
