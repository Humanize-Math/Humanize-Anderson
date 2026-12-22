import Critical.OriginMassReal
import Critical.JointRates

/-! The activity hypothesis in the mass column is a consequence
of the usual safety of the earlier levels on a common mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMassPriorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Charge

theorem alarm_budget (hp : w ∈ Plate β J A) (hn : 1 ≤ A)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hf : ⌊-w.1⌋₊ = ⌊A⌋₊) (hj : j < s.grid.k) :
    let a := s.fixedCourse h.pos w.2.1
    Seed.deviation a.i a.x a.τ (a.r.t (j+1)) ≤ Real.exp (-β*A) := by
  intro a
  have hx : |a.x| ≤ 2*β/1000 := by
    change |h.data.i.y*Real.sqrt h.data.G.det/h.data.i.length-1| ≤ _
    rw [data,clock_eq _ _ h.inside,(values h.pos w.2.1 h.inside).2.2,record_length]
    exact hp.2.2.clock
  have hi : a.i.length ≤ 2*A := by
    change (record h.pos w.2.1).i.length ≤ _
    rw [record_length]
    linarith only [hn,(Plate.limits hp s.pos.le).2]
  have he : a.τ = micro (2+1) B a.i := by
    change micro (2+1) B (record s.pos 0).i = micro (2+1) B (record h.pos w.2.1).i
    rw [micro,micro,record_length,record_length,hf]
  have hw : Real.sqrt (a.r.t (j+1)) ≤ Real.exp (-β*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*A + -β*A = -2*β*A by ring]
    exact s.grid.last _ hj
  have hw' := Real.log_le_log (Real.sqrt_pos.mpr (a.r.pos _)) hw
  rw [Real.log_exp] at hw'
  have hh := Seed.location (i := a.i) (a.r.pos (j+1)) (by norm_num : (0:ℝ) ≤ 2+1)
    (s.start 0).hb ht
  rw [one_div,Real.log_inv,← he] at hh
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 a.i.length_pos.le
  have h₁ := mul_le_mul_of_nonneg_left hi q.beta.le
  have h₂ := mul_pos q.beta a.i.length_pos
  rw [Seed.deviation,Real.exp_le_exp]
  linarith only [hh,hw',h₀,h₁,h₂]

theorem earlier_safe (hp : w ∈ Plate β J A) (hn : 1 ≤ A)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hf : ⌊-w.1⌋₊ = ⌊A⌋₊) (hj : j ≤ s.grid.k)
    (hv : priorSafe (s.fixedCourse h.pos w.2.1) P j) :
    h.Activation j (Real.exp (-β*A)) := by
  intro l hl i
  let a := s.fixedCourse h.pos w.2.1
  have he : ⌊a.i.length⌋₊ = ⌊A⌋₊ := by
    change ⌊(record h.pos w.2.1).i.length⌋₊ = _
    rw [record_length,hf]
  have hh := (hv l hl).safe i
  change (law P : Measure (Space Ω)).real
    {z | m.alarm s.grid h.symbol ⌊a.i.length⌋₊ l (h.stage l) ((s.grid.tiles l).center i) z}
      ≤ Seed.deviation a.i a.x a.τ (a.r.t (l+1)) at hh
  rw [he] at hh
  have hs := m.alarms W s.grid h.symbol s.rolling_good.2.1.1 h.source l i
  exact (measureReal_mono hs).trans (hh.trans (h.alarm_budget hp hn ht hf (hl.trans_le hj)))

end Room

theorem mass_of_prior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    priorSafe (s.fixedCourse hw.self_of_nhds.pos w.2.1) P
      (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))) →
    ∀ e : Bounds, ‖(s.measurements p hu hw e).z 0 (0,1,0,0)‖ ≤ 1/50 := by
  let U := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [mass_column W φ m B J q.beta hu,
    eventually_ge_atTop (20*U/β)] with N hm hn
  intro A θ s w hw p hp hf hv
  have hA := p.positive.le.trans p.low
  have ht : U ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm U,mul_comm β]
    exact (div_le_iff₀ q.beta).mp (hn.trans p.low)
  have he := hp.2.2.strength.2.trans (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8)
  have hg := (Real.pi_pos.trans_le hp.2.2.strength.1).le
  have hq := pow_le_pow_left₀ hg he 2
  rw [mul_pow,Real.sq_sqrt hw.self_of_nhds.pos.le] at hq
  have hh := (mul_le_mul_of_nonneg_left (p.low.trans hp.1) (sq_nonneg w.2.1.2.1)).trans hq
  exact hm s hw p hp (hh.trans_eq (by norm_num)) (hw.self_of_nhds.earlier_safe hp hA ht hf
    (Shot.initial_index p hu s).le hv)

end Gauge
end Critical.Shield.Method.Vary
