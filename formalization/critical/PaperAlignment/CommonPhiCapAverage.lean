import PaperAlignment.CommonPhiCapPair

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix RollingNoise.Six
open scoped ContinuousMap
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j ≤ a.grid.k)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {X : ℝ} (p : a.Account X) (hw : ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u)

private theorem average_square {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {F : Z → ℝ} (h : Integrable F μ) (k : Integrable (fun z => F z^2) μ) :
    (∫ z, F z ∂μ)^2 ≤ ∫ z, F z^2 ∂μ := by
  let c := ∫ z, F z ∂μ
  have he : 0 ≤ ∫ z, (F z^2 + c^2) - 2*c*F z ∂μ := by
    exact integral_nonneg fun z => by change (0:ℝ) ≤ _; nlinarith only [sq_nonneg (F z - c)]
  have hh : Integrable (fun z => F z^2 + c^2) μ := k.add (integrable_const _)
  rw [integral_sub hh (h.const_mul (2*c)),
    integral_add k (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,
    integral_const_mul] at he
  unfold c at he
  nlinarith only [he]

def facePrice (a : Gauge W φ m B n) (X : ℝ) (w u : Input) (t : ℝ) :=
  let τ := time (-t)
  (τ/(δ₀)) * (8*‖kinetic (w.2.1-u.2.1)‖ * (1+(1+τ*(q.setup.potential/a.startTime))/(δ₀)) +
    Real.sqrt (Real.exp (Gauge.historyExponent m*n)^2 * X^14 * dist u w ^ 2) * (τ/(δ₀)))

include hj hw p h in
theorem faceMean_cost :
    ∀ᶠ u in 𝓝 w, ∀ (g : PhiPlane a hₐ u) (t : a.grid.arc j),
      ‖g.faceMean hj t - h.faceMean hj t‖ ≤ facePrice a X w u t.val := by
  filter_upwards [h.extended_increment hj hw p] with u hu
  intro g t
  let F z := ‖extended a hₐ j u z - extended a hₐ j w z‖
  let K := time (-t.val)/(δ₀)
  let A := 8*‖kinetic (w.2.1-u.2.1)‖ *
    (1+(1+time (-t.val)*(q.setup.potential/a.startTime))/(δ₀))
  have hm : AEStronglyMeasurable F (P₀) :=
    ((extended_meas (a:=a) (hₐ:=hₐ) (j:=j) u).sub (extended_meas w)).norm.aestronglyMeasurable
  have hi : Integrable F (P₀) :=
    ((memLp_two_iff_integrable_sq hm).mpr hu.1).integrable (by norm_num)
  have he := Real.le_sqrt_of_sq_le ((average_square hi hu.1).trans hu.2)
  have hk : 0 ≤ K := div_nonneg (time_pos _).le (h.faceValue hj t).pos.le
  have hh : Integrable (fun z => A + F z*K) (P₀) :=
    (integrable_const _).add (hi.mul_const K)
  rw [faceMean,faceMean,← integral_sub (g.face_integrable hj t) (h.face_integrable hj t)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((g.face_integrable hj t).sub (h.face_integrable hj t)).norm
    (hh.const_mul K) (h.face_pair_bound hj g t)).trans ?_
  rw [integral_const_mul,integral_add (integrable_const _) (hi.mul_const K),integral_const,
    measureReal_univ_eq_one,one_smul,integral_mul_const]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hk)) hk

end PhiPlane
end Critical.Shield.Prescribed
