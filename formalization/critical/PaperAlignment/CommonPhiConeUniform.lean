import PaperAlignment.CommonPhiColumnChart
import PaperAlignment.CommonPhiConeAverage
import PaperAlignment.CommonPhiConeYoung
import PaperAlignment.CommonPhiConeRespond

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}


theorem radius_small (q : Plan β) :
    ∀ᶠ n : ℕ in atTop, 2*Real.pi*Real.sqrt (Real.exp (-2*β*(n:ℝ))) ≤ 1 := by
  have hn := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2*Real.pi)^2/(2*β)))
  filter_upwards [hn] with n hn'
  have he := (div_le_iff₀ (mul_pos zero_lt_two q.setup.beta)).mp hn'
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt (Real.exp_pos _).le,one_pow,neg_mul,neg_mul,
      Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [he,Real.add_one_le_exp (2*β*(n:ℝ))]

variable [StandardBorelSpace Ω]
theorem uniform_slopes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {m : Method q.setup} {B : ℝ} {a : Gauge W φ m B n}
      {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)} {w : Input}
      (h : PhiPlane a hₐ w) {j : ℕ} (hj : j < a.grid.k), MovingProbes m →
      let t := a.grid.t (j+1)
      ModeSlope (h.faceMean hj.le (arcEnd a j)) t t η D ∧
      ModeSlope (h.faceSecond hj) t (t^2) η D := by
  obtain ⟨κ,hκ,hk⟩ := weighted_resolvent (W:=W) (φ:=φ) q
  obtain ⟨C,hC⟩ := Mass.spatial_cost (by positivity : 0 < κ/3)
  let c := 2/(10*q.setup.δ)
  let d (a : ℝ) := slopePrice ((a+a)*coneRatio κ C) η
  have hd : 0 ≤ d c := by unfold d slopePrice; positivity
  refine ⟨max (d c) (d (c^2)),hd.trans (le_max_left _ _),?_⟩
  filter_upwards [radius_small q] with n hn
  intro m B a Gₐ hₐ w h j hj hm t
  let r := Real.sqrt t
  have hp := a.grid.pos (j+1)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have he : t = r^2 := (Real.sq_sqrt hp.le).symm
  have hu : r ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using grid_subunit hj⟩)
  have hπ : 2*Real.pi*r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (a.grid.last _ hj)) (by positivity)).trans hn
  have hc : 0 ≤ c := div_nonneg zero_le_two (mul_nonneg (by norm_num) q.setup.pos.le)
  obtain ⟨h₁,h₂⟩ := h.weighted_means hj (mul_nonneg hc (sq_nonneg r)) (hk h hj hr hu hπ he)
  obtain ⟨ha,hb⟩ := h.stationary_moments hj hm
  rw [mul_pow] at h₂
  rw [he]
  exact ⟨ha.cone_slope hκ hr hu (sq_nonneg _) h₁ hC hη (le_max_left _ _),
    hb.cone_slope hκ hr hu (sq_nonneg _) h₂ hC hη (le_max_right _ _)⟩

end PhiPlane
end Critical.Shield.Prescribed
