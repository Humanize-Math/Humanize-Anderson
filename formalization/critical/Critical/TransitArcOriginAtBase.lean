import Critical.TransitArcPrefixAlarm
import Critical.TransitArcOriginColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginAtBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem rare_origin : ∀ᶠ N in atTop,
    Real.exp (-N) ≤ 1/100 / root N^4 := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(4:ℕ):ℝ) (1:ℝ) zero_lt_one
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    eventually_ge_atTop (1:ℝ)] with A hA hn
  change A^((4:ℕ):ℝ)*Real.exp (-(1:ℝ)*A) ≤ 1/100 at hA
  rw [Real.rpow_natCast,neg_one_mul,mul_comm] at hA
  have hx : 1 ≤ root A := Real.one_le_rpow hn (by norm_num)
  have hy : root A ≤ A := (le_self_pow₀ hx (by decide : (100:ℕ) ≠ 0)).trans_eq
    (hundred (zero_lt_one.trans_le hn))
  have hz := zero_lt_one.trans_le hx
  exact (le_div_iff₀ (by positivity : 0 < root A^4)).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hy 4) (Real.exp_pos _).le).trans hA)

def OriginAtBase (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ)
    (hu : β ≤ 1/100000000) : Prop :=
  ∀ {M θ R u : ℝ} {g : Gauge W φ m B M} {x : State},
    MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (fr : g.FreeLevel x) (p₁ : Fit N M θ),
    OriginColumns ((g.scheduled p₁ hu (Nat.zero_le _)).kineticRow
      fr.around.self_of_nhds fr.around (Tangent.Radii.radius N M θ 0)) x.2.1 N

theorem origin_at_base (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, OriginAtBase W φ m B J N hu := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (alarm_windows q.beta B)
  filter_upwards [origin_columns W φ m B (J/2) q.beta hu,
    rare_origin,eventually_ge_atTop A] with N hf hr hn M θ R u g x hi hx fr p₁
  let h := fr.around.self_of_nhds
  let p := g.scheduled p₁ hu (Nat.zero_le _)
  have hp := plate_at_base hx
  have he : h.data.g = x.2.1 := (values h.pos x h.inside).2.1
  have hq := (h.plate_strength hp p₁).2.1
  rw [he] at hq
  have hb : x.2.1^2*N ≤ 64 :=
    (mul_le_mul_of_nonneg_left p₁.low (sq_nonneg _)).trans ((le_div_iff₀ g.pos).mp hq)
  have hy : Real.log (Tangent.Radii.radius N M θ 0) ≤ -β*M := (first_early p₁).trans (by
    linarith only [mul_le_mul_of_nonneg_right hu g.pos.le,g.pos])
  have hw := hA M (hn.trans p₁.low)
  refine hf g fr.around p₁ hp hb (active_at_base hi hx h hw.1 hw.2 p.bound) ?_
  refine (fr.rare p hy h).trans ((Real.exp_le_exp.mpr ?_).trans hr)
  have hc : 1 ≤ crudePrice m + 2 := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  linarith only [mul_le_mul_of_nonneg_right hc g.pos.le,p₁.low]

end Gauge
end Critical.Shield.Method.Vary
