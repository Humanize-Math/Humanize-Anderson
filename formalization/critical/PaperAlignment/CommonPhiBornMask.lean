import PaperAlignment.CommonPhiLocalMask
import Critical.BornSum
import Critical.RadialConvolution

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBornMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Micro
local notation "f₀" => Mass.unitVector


open Outer

local instance commonPhiBornMaskMeasure : MeasurableSpace C(UnitTorus,ℝ) := borel _
local instance commonPhiBornMaskBorel : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩

def firingWeight (j : ℕ) (x : UnitTorus) (y : ℕ → Ω) :=
  h.mask j (restore W y) x ^ 2

def firingOp (j : ℕ) (y : ℕ → Ω) := Screen.multiplication (h.mask j (restore W y))

theorem firing_bound (j : ℕ) : Outer.Density.Bounds (h.firingWeight j) (h.firingOp j) := by
  constructor
  · intro u
    exact (VaryMass.multiplication_cont.clm_apply continuous_const).measurable.comp
      (h.mask_sample j)
  intro z f
  rw [←complexL2_integral_norm_sq]
  apply le_of_eq
  apply integral_congr_ae
  let b := h.mask j (restore W z)
  let g : C(UnitTorus, ℂ) := ⟨fun x => (b x : ℂ),Complex.continuous_ofReal.comp b.continuous⟩
  filter_upwards [torusMultiplication_coe g f] with x hx
  change ‖torusMultiplication g f x‖^2 = b x ^ 2 * ‖f x‖^2
  rw [hx,norm_mul,mul_pow,show g x = (b x:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem firing_small {p : ℝ} (hp : 0 ≤ p) (j : ℕ)
    (hf : ∀ x, (P₀).real (h.fires j x) ≤ p^2) :
    Outer.Density.Small (Seed.product P) (h.firingWeight j) p := by
  have hc : Continuous (fun t : C(UnitTorus,ℝ) × UnitTorus => t.1 t.2) := continuous_eval
  have hm : Measurable (Function.uncurry (h.firingWeight j)) :=
    (hc.measurable.comp (((h.mask_sample j).comp measurable_snd).prodMk measurable_fst)).pow_const 2
  have hh (x : UnitTorus) : Integrable (fun z => h.firingWeight j x z ^ 2) (P₀) ∧
      (∫ z, h.firingWeight j x z ^ 2 ∂(P₀)) ≤ p^2 := by
    have hu : MeasurableSet (h.fires j x) := by
      exact (measurableSet_eq_fun ((ContinuousMap.evalCLM ℝ x).continuous.measurable.comp
        (h.mask_sample j)) (show Measurable (fun _ : ℕ → Ω => (0:ℝ)) from measurable_const)).compl
    have hi := (integrable_const (μ:=(P₀)) (1:ℝ)).indicator hu
    have he (z) : h.firingWeight j x z ^ 2 ≤ (h.fires j x).indicator (fun _ => (1:ℝ)) z := by
      by_cases hz : z ∈ h.fires j x
      · rw [indicator_of_mem hz]
        exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (h.mask_range j z x).1
          (h.mask_range j z x).2)
      rw [indicator_of_not_mem hz,firingWeight,show h.mask j (restore W z) x = 0 from
        not_ne_iff.mp hz]
      simp
    have hi' : Integrable (fun z => h.firingWeight j x z ^ 2) (P₀) := by
      refine hi.mono' ((hm.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact he z
    refine ⟨hi',(integral_mono hi' hi he).trans ?_⟩
    rw [integral_indicator hu,setIntegral_const,smul_eq_mul,mul_one]
    exact hf x
  exact ⟨hp,hm,fun _ _ => sq_nonneg _,fun x => (hh x).1,fun x => (hh x).2⟩

end PhiPlane
end Critical.Shield.Prescribed
