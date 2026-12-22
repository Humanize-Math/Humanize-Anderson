import PaperAlignment.CommonPhiScatterEntry
import PaperAlignment.CommonPhiBandPhysical

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiScatterIdentityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

local notation "f₀" => Mass.unitVector
variable {k' : Grid 4}

include hj in
theorem band_ne_zero (hσ : 0 < σ) (hn : Real.exp 4 ≤ n)
    (hk : k' ∈ bandSet (α₀) (τ) n hσ) : k' ≠ 0 := by
  intro he
  subst k'
  have hh := (mem_bandSet.mp hk).1
  rw [slot_reference_zero,mul_one] at hh
  have he := Real.log_le_log (Real.exp_pos _) hn
  rw [Real.log_exp] at he
  linarith only [a.grid.unit _ hj,hh,he]

theorem slot_band (hσ : 0 < σ) (hn : Real.exp 4 ≤ n) (y : ℕ → Ω) :
    bandDefect (α₀) (τ) σ n (h.inverseAt hj y) =
      ∑ k ∈ bandSet (α₀) (τ) n hσ, cutoffGreenSymbol (τ) ((α₀).ω k)^2 *
        ‖h.responseSlot hj k y‖^2 := by
  rw [bandDefect,band_sum (α₀) (τ) n hσ]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h.response_coef hj (band_ne_zero hj hσ hn hk),norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (cutoffGreenSymbol_pos (a.grid.pos _) ((α₀).pos k)).le]

variable [StandardBorelSpace Ω]
theorem variance_sum (hm : MovingProbes m) (hσ : 0 < σ) (hn : Real.exp 4 ≤ n)
    (hi : Integrable (fun y => bandDefect (α₀) (τ) σ n (h.inverseAt hj y)) (P₀)) :
    (∫ y, bandDefect (α₀) (τ) σ n (h.inverseAt hj y) ∂(P₀)) =
      ∑ k ∈ bandSet (α₀) (τ) n hσ, cutoffGreenSymbol (τ) ((α₀).ω k)^2 *
        h.responseVariance hj k := by
  let c (k : Grid 4) := cutoffGreenSymbol (τ) ((α₀).ω k)^2
  let f (k : Grid 4) (y : ℕ → Ω) := c k * ‖h.responseSlot hj k y‖^2
  let b := bandSet (α₀) (τ) n hσ
  have he (y) : bandDefect (α₀) (τ) σ n (h.inverseAt hj y) = ∑ k ∈ b, f k y :=
    h.slot_band hj hσ hn y
  have hf (k) (hk : k ∈ b) : Integrable (f k) (P₀) := by
    have hc : StronglyMeasurable (h.responseSlot hj k) := by
      have hh := h.response_off hj (band_ne_zero hj hσ hn hk)
      rw [funext hh]
      exact ((channel k 0).continuous.comp_stronglyMeasurable
        (h.inverseAt_strong hj)).const_smul _
    refine hi.mono' ?_ (.of_forall fun y => ?_)
    · have hh : Continuous (fun z : ℂ => c k * ‖z‖^2) := by fun_prop
      exact (hh.comp_stronglyMeasurable hc).aestronglyMeasurable
    · have hp (k) : 0 ≤ f k y := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_of_nonneg (hp k),he]
      exact Finset.single_le_sum (fun k _ => hp k) hk
  simp_rw [he]
  rw [integral_finset_sum _ hf]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h₀ := h.response_centered hj hm (band_ne_zero hj hσ hn hk)
  simp only [f,c,responseVariance,h₀,sub_zero,integral_const_mul]

end PhiPlane
end Critical.Shield.Prescribed
