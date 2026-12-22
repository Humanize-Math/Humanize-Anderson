import PaperAlignment.CommonPhiStrict
import PaperAlignment.CommonPhiIncrement
import Critical.PivotLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable (hw : ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u) {X : ℝ} (p : a.Account X)

theorem extended_meas (u : Input) : StronglyMeasurable (extended a hₐ j u) := by
  by_cases hu : PhiPlane a hₐ u
  · have he : extended a hₐ j u = hu.phase j ∘ restore W := by
      funext z
      rw [extended,dif_pos hu]
      rfl
    rw [he]
    exact (hu.allowed.phiStrongPre hₐ j).comp_measurable (restore_measurable W)
  · have he : extended a hₐ j u = fun _ => 0 := by
      funext z
      rw [extended,dif_neg hu]
    rw [he]
    exact stronglyMeasurable_const

include p hj hw h in
theorem extended_increment :
    ∀ᶠ u in 𝓝 w, Integrable (fun z => ‖extended a hₐ j u z - extended a hₐ j w z‖^2) (P₀) ∧
      (∫ z, ‖extended a hₐ j u z - extended a hₐ j w z‖^2 ∂(P₀)) ≤
        Real.exp (Gauge.historyExponent m*n)^2 * X^14 * dist u w ^ 2 := by
  obtain ⟨R,hR,hR',hr⟩ := h.toPosition.scale_window
  filter_upwards [hr,hw] with u hu g
  obtain ⟨hi,hb⟩ := Position.charge_second p g.toPosition h.toPosition hR hR' (hu g.toPosition)
    (hr.self_of_nhds h.toPosition)
  let Y := Real.exp (Gauge.historyExponent m*n)
  let f (z : ℕ → Ω) := ‖extended a hₐ j u z - extended a hₐ j w z‖^2
  let D (z : ℕ → Ω) := Position.charge X g.toPosition h.toPosition z
  have he (z) : f z ≤ Y^2 * D z^2 := by
    unfold f
    rw [extended,extended,dif_pos g,dif_pos h,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Position.phiCoversHistory p g.toPosition h.toPosition hₐ hj (restore W z)) 2
  have hh : Integrable f (P₀) := by
    refine (hi.const_mul (Y^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact (((extended_meas (a:=a) (hₐ:=hₐ) (j:=j) u).sub (extended_meas w)).norm.pow _).aestronglyMeasurable
    exact (Real.norm_of_nonneg (sq_nonneg _)).le.trans (he z)
  refine ⟨hh,(integral_mono hh (hi.const_mul (Y^2)) he).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

include hw hj in
theorem rate_meas (v : Input) :
    AEStronglyMeasurable (h.rate j v) ((P₀).restrict (h.safeSet j)) := by
  let t (i : ℕ) := 1/((i:ℝ)+1)
  have ht : Tendsto (fun i => (w,t i)) atTop (offsets w) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall fun i => (by change t i ≠ 0; unfold t; positivity)⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop ?_ (h.strict hj hw v _ ht)
  intro i
  exact (((extended_meas (a:=a) (hₐ:=hₐ) (j:=j) (w + t i • v)).sub (extended_meas w)).const_smul (t i)⁻¹).aestronglyMeasurable

include hw hj p in
theorem rate_integrable (v : Input) :
    IntegrableOn (h.rate j v) (h.safeSet j) (P₀) := by
  have hi := (h.strict hj hw).integral (h.extended_increment hj hw p) v
  exact ((memLp_two_iff_integrable_sq_norm (h.rate_meas hj hw v)).mpr hi).integrable (by norm_num)

include hw hj p in
theorem tangentJet_integrable (v : Input) :
    IntegrableOn (fun z => h.tangentJet j z v) (h.safeSet j) (P₀) :=
  (h.rate_integrable hj hw p v).congr ((h.tangentJet_eq hj hw v).mono fun _ hz => hz.symm)

end PhiPlane
end Critical.Shield.Prescribed
