import Critical.TangentFlowPulseCold
import Critical.ScoreSupply
import Critical.MeterResponseCost

/-! Continuity of the preaveraged arc at fixed mesh and indices,
including the integer endpoint where no gauge at the same floor is available. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseMoveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



variable {Y : ℝ} (a : s.Account Y) {z : ℕ → Ω} {b : ℕ → Input}
  (g : ∀ i, s.Room (b i))

theorem sample_move (hb : Tendsto b atTop (𝓝 w)) :
    ∀ᵐ z ∂ν₀, Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0) := by
  have he : Tendsto (fun n => dist (b n) w) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hb
  have hε : Tendsto (fun n => (g n).data.i.ε) atTop (𝓝 h.data.i.ε) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (g n).scale_dist h) he)
  let D : Set ℝ := Insert.insert h.data.i.ε (Set.range fun n => (g n).data.i.ε)
  have hc : D.Countable := (countable_range _).insert _
  have hx : ∀ᵐ z ∂ν₀, ContinuousOn
      (fun t => φ.sample (Seed.copy W 0) t z) D := by
    refine (RollingNoise.sample_cont φ (Real.exp_pos (-(A+2))) (Seed.copy W 0)
        (h.indexScale.property.1.trans h.indexScale.property.2) hc (ε := id) continuousOn_id ?_)
    rintro t (rfl|⟨n,rfl⟩)
    · exact h.indexScale.property
    exact (g n).indexScale.property
  filter_upwards [hx] with z hz
  have ht : Tendsto (fun i => (g i).noise z) atTop (𝓝 (h.noise z)) :=
    (hz _ (mem_insert _ _)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hε,.of_forall fun n => Or.inr ⟨n,rfl⟩⟩)
  simpa only [charge,mul_zero,add_zero,abs_zero] using
    ((he.const_mul (Y^5)).add ((tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul 8)).abs

include a in
theorem moving_arc_green (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    Tendsto (fun i => ((g i).contact hj hy).G z) atTop (𝓝 ((h.contact hj hy).G z)) := by
  let T := RealAxis.HeatSymbol.time (-y)/β
  let M := q.setup.potential/s.startTime
  let C := T*(8*(1+M*T)+T)*Real.exp (historyExponent m*A)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (g := fun i => C*|charge Y (g i) h z|) (fun i => ?_) (by simpa using he.const_mul C))
  have hc := covers_dist a (g i) h z
  let F := Real.exp (historyExponent m*A) * charge Y (g i) h z
  have hf : charge Y (g i) h z ≤ F := le_mul_of_one_le_left (dist_nonneg.trans hc)
    (Real.one_le_exp_iff.mpr (mul_nonneg (historyExponent_nonneg m) s.pos.le))
  have h₀ := (dist_nonneg.trans hc).trans hf
  have h₁ : ∀ l k, |(g i).data.G l k - h.data.G l k| ≤ F :=
    fun l k => ((g i).matrix_dist h l k).trans (hc.trans hf)
  have h₂ : ‖((g i).stage j).V (restore W z) - (h.stage j).V (restore W z)‖ ≤ F :=
    history_exp (g i) h z hj (covers_matrix a (g i) h z) (covers_field a (g i) h z)
  dsimp only
  rw [dist_eq_norm,abs_of_nonneg (dist_nonneg.trans hc)]
  unfold C
  rw [mul_assoc]
  exact VaryMatrix.inverse_lip (d := (g i).stage j) (e := h.stage j) (s := -y)
    (C := T) (g i).cube h.cube ((g i).kinetic_stage _) (h.kinetic_stage _) h₀ h₁ h₂
    (h.bounded hj _) (((g i).contact hj hy).inverse z) ((h.contact hj hy).inverse z)
    (((g i).contact hj hy).solve z).choose_spec.2 ((h.contact hj hy).solve z).choose_spec.2


include a in
theorem moving_arc (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    Tendsto (fun i => ((g i).contact hj hy).field z) atTop (𝓝 ((h.contact hj hy).field z)) := by
  have hG := h.moving_arc_green a g hj hy he
  have hV : Tendsto (fun i => ((g i).contact hj hy).b.V z) atTop
      (𝓝 ((h.contact hj hy).b.V z)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (g:=fun i => Real.exp (historyExponent m*A)*|charge Y (g i) h z|) (fun i => ?_)
        (by simpa only [mul_zero] using he.const_mul (Real.exp (historyExponent m*A))))
    exact (history_exp (g i) h z hj (covers_matrix a (g i) h z)
      (covers_field a (g i) h z)).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
        (Real.exp_pos _).le)
  exact hV.neg.add ((hV.mul hG).mul hV)

include a in
theorem moving_slot (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hb : Tendsto b atTop (𝓝 w)) {t : ℝ} (ht : 0 < t) (p : UnitTorus × UnitTorus) :
    ∀ᵐ z ∂ν₀, Tendsto (fun i => physicalHeatSmoothedKernel ht
      (((g i).contact hj hy).field z) p) atTop
      (𝓝 (physicalHeatSmoothedKernel ht ((h.contact hj hy).field z) p)) := by
  have hc : Continuous (fun V : Op => physicalHeatSmoothedKernel ht V p) := by
    unfold physicalHeatSmoothedKernel
    fun_prop
  filter_upwards [h.sample_move (Y:=Y) g hb] with z hz
  exact (hc.tendsto _).comp (h.moving_arc a g hj hy hz)

end Room
end Gauge
end Critical.Shield.Method.Vary

