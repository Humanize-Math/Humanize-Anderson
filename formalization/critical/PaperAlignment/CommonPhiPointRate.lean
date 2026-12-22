import PaperAlignment.CommonPhiPointChart

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPointRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

local notation "Args" => (ℝ × State) × MatrixData
variable {c : ℝ} {M D : KineticMatrix}

variable {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

/-- Coordinates enter as (L,c,q,G,Gₐ). In every difference D stays fixed. -/
def observation (σ : ℝ) (f : UnitTorusL2) (L c Q : ℝ) (M D : KineticMatrix) :=
  MovingCap.monitor hj hs σ f (chart L c Q M D)

theorem varies_inside (hp : chart L c Q M D ∈ MovingCap.admissible a) (v : State) :
    ∀ᶠ h : ℝ in 𝓝 0,
      chart (L+h) (c+h*v.1) (Q+h*v.2.1) (M+h • velocityMatrix v) D ∈
        MovingCap.admissible a := by
  simp_rw [chart_slope]
  have hc : Continuous (fun t : ℝ => chart L c Q M D + t • MovingCap.slope v) := by fun_prop
  exact hc.continuousAt.eventually ((MovingCap.admissible_open a).mem_nhds
    (by simpa only [zero_smul,add_zero] using hp))

theorem point_rate {C : ℝ} {f : UnitTorusL2}
    (h : MovingCap.SmallSlope hj hs (chart L c Q M D) v σ f C) :
    limsup (fun t : ℝ =>
      ‖observation hj hs σ f (L+t) (c+t*v.1) (Q+t*v.2.1) (M+t • velocityMatrix v) D -
        observation hj hs σ f L c Q M D‖ / |t|) (𝓝[≠] 0) ≤ C := by
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_le _ (fun _ => div_nonneg (norm_nonneg _) (abs_nonneg _))) ?_
  have ht : Tendsto (fun t : ℝ => (chart L c Q M D,t)) (𝓝[≠] 0)
      (𝓝 (chart L c Q M D,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [ht.eventually h,self_mem_nhdsWithin] with t he hn
  rw [observation,observation,chart_slope,←dist_eq_norm,div_le_iff₀' (abs_pos.mpr hn)]
  exact he

end FrozenMatrix
end Critical.Shield.Prescribed
