import PaperAlignment.CommonPhiQuietPrice

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPrefixTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def badSeed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (D : ℝ) (i : Cutoff) :=
  restore W ⁻¹' changed φ (Seed.copy W 0) D i

theorem badSeed_measurable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (D : ℝ) (i : Cutoff) : MeasurableSet (badSeed W φ D i) :=
  (Seed.bad_measurable φ (Seed.copy W 0) D i).preimage (restore_measurable W)

theorem badSeed_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∃ N₀ : ℝ, ∀ i : Cutoff, N₀ ≤ i.length → i.strength ≤ 2*Real.pi →
      (P₀).real (badSeed W φ B₀ i) ≤ Real.exp (-i.length) := by
  obtain ⟨B,hB,ht⟩ := φ.truncation_error (Seed.copy W 0)
    (show 0 < 2*Real.pi by positivity) (show (0:ℝ) < 1 by norm_num)
  have he : Tendsto (fun N : ℝ => Real.exp (-N)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
      Eventually.of_forall fun _ => Real.exp_pos _⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (he.eventually ht)
  refine ⟨max B 1,le_max_right _ _,N₀,?_⟩
  intro i hi hs
  have h := hN₀ i.length hi
  have heps : Real.exp (-i.length) = i.ε := by
    rw [Real.exp_neg,show Real.exp i.length = 1/i.ε from
      Real.exp_log (one_div_pos.mpr i.positive),one_div,inv_inv]
  rw [heps] at h

  rw [neg_mul,one_mul] at h
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono ?_).trans h)
  intro ω hω hfix
  apply hω
  change clampedPotential (max B 1) i.strength i.ε (Resampling.field φ (Seed.copy W 0) i (restore W ω)) =
    rawPotential i.strength i.ε (Resampling.field φ (Seed.copy W 0) i (restore W ω))
  rw [restore_field]
  refine (clampedPotential_eq_iff (hB.le.trans (le_max_left _ _)) _).mpr ?_
  intro z
  have hb := (clampedPotential_eq_iff hB.le _).mp hfix z
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hg' : coupling i.strength i.ε ≤ coupling (2 * Real.pi) i.ε :=
    div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
  rw [abs_mul,abs_of_nonneg (hg.le.trans hg')] at hb
  rw [abs_mul,abs_of_pos hg]
  exact ((mul_le_mul_of_nonneg_right hg' (abs_nonneg _)).trans hb).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end PhiPlane
end Critical.Shield.Prescribed
