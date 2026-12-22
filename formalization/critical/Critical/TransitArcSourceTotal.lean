import Critical.TransitArcSourceTime
import Critical.TransitArcPrefixAlarm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceTotalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room


open Cubic.Feed (Early rareScale rare_four rare_fee early)

def MassSwitchLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) :=
  ∀ {g : Gauge W φ m B M} {x : State} {R u J y N σ t : ℝ} {i : ℕ}
    (h : g.Room (-M,x,0)) (X : Bloc) {L : Coordinates.Kinetic},
    MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    (∀ᶠ z in 𝓝 (-M,x,(0:State)), g.Room z) → g.Shot y → y ≤ -β*M →
    1 ≤ N → N ≤ M → ‖L‖ ≤ σ →
    Cubic.jumps g.grid.logPoint (h.massAdjust t X L) i (g.grid.firstFace y) ≤ driftScale N σ

theorem mass_switch_laws (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ M in atTop, MassSwitchLaw W φ m B M := by
  obtain ⟨C,hC,hc⟩ := jump_ordinary W φ m B
  filter_upwards [alarm_windows q.beta B,early q.beta,rare_fee q.beta q.setup.loss.K q.setup.M C]
    with M hw he hf g x R u J y N σ t i h X L hi hx hz p hy hn hM hL
  let ρ := rareScale β M
  have hρ : 0 ≤ ρ := by unfold ρ rareScale; positivity
  have hσ := (norm_nonneg _).trans hL
  let D := 2*q.setup.M*ρ*C*C*σ
  have hD : 0 ≤ D := by
    have := q.setup.nonneg
    unfold D
    positivity
  have hp := zero_lt_one.trans_le hn
  have hr : 1 ≤ Tangent.Origin.root N := Real.one_le_rpow hn (by norm_num)
  have ht := zero_lt_one.trans_le hr
  have ha : Tangent.Origin.root N^2 ≤ M :=
    (pow_le_pow_right₀ hr (by decide : 2 ≤ 100)).trans ((hundred hp).le.trans hM)
  have hk : ((Finset.Ico i (g.grid.firstFace y)).card:ℝ) ≤ q.setup.loss.K*M := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans p.bound)).trans g.grid.count
  refine le_trans (b:=∑ _l ∈ Finset.Ico i (g.grid.firstFace y), D) (Finset.sum_le_sum ?_) ?_
  · intro l hl
    have hj : l+1 ≤ g.grid.firstFace y := (Finset.mem_Ico.mp hl).2
    have hj' : l < g.grid.k := hj.trans p.bound
    have hπ := he.circle _ ((g.grid.logPoint_mono hj).trans (p.arc.1.trans hy))
    rw [jump_clock hj'] at hπ
    have hq := active_at_base hi hx h hw.1 hw.2 hj'
    have hm := hc h hj' hπ hq (Real.exp_pos _).le hρ (rare_four β M) 0 0
      (forward t x.2.1 X)
    refine (h.massAdjust_jump hz hj' t X hm).trans ?_
    have he₀ : frequency 0 = 0 := by simp [frequency,squareSum,periodicFrequency,gridPoint]
    rw [jumpWeight,he₀,mul_zero,add_zero,mul_one,Shot.priceAt]
    have h₀ := g.grid.pos (l+1)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hL
      (show 0 ≤ 2*q.setup.M*ρ*C*C by have := q.setup.nonneg; positivity))
    field_simp
    ring
  rw [Finset.sum_const,nsmul_eq_mul,driftScale,le_div_iff₀ (pow_pos ht 2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hk hD) ha (sq_nonneg _)
    (mul_nonneg ((Nat.cast_nonneg _).trans hk) hD)).trans (hf hσ)

end Room
end Gauge
end Critical.Shield.Method.Vary
