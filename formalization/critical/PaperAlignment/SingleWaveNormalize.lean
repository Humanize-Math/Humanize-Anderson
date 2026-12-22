import PaperAlignment.SingleWaveIdentify
import PaperAlignment.SingleWaveError

/-! Exact error identities for a fixed face. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveNormalizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000


open Waves Shield Shield.Reset Trajectory.FirstContact
open RealAxis RealAxis.HeatSymbol
variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i j : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
  {K : Space Ω → Fourier}
  (x : WaveControl r i (normalProduct (Seed.product P)) K y.b.A)
  (v : Reference y)


local notation "E" => torusOperatorMode 1
local notation "D" => (s.data i)

theorem off_identity (h : Prescribed s j i) (hv : v.G = 1)
    (ht : Real.exp (-y.s) = s.d i) (k : Grid 4) (ω : Space Ω) :
    offDiag j i k (K ω) - v.offAt k ω =
      2*Real.exp ((s.r i)^2*(1+frequency k/2)) / (Waves.heat (s.d i) k * Waves.heat (s.d i) 0) *
        (interpolate D (halfCos k) zeroMode (K ω) -
          x.target ((D).P (halfCos k)) ((D).P zeroMode) ω) := by
  have hh : interpolate D (cosine k) zeroMode (K ω) =
      2 * interpolate D (halfCos k) zeroMode (K ω) := by
    unfold interpolate
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm (2:ℝ),show 2 * (⟪halfCos k,damped D a (K ω) zeroMode⟫_ℂ).re =
      (⟪cosine k,damped D a (K ω) zeroMode⟫_ℂ).re from half_read k _]
  have hy : y.S = (s.d i)^2 := congrArg (·^2) ht
  rw [Waves.offDiag,h.probe_eq,←h.left,←h.right,hh,Reference.offAt,ht,
    target,x.at_face v hv hy]
  change _ - _ * read (cosine k) zeroMode (v.R ω) = _
  rw [←half_read,←off_heat s i k (v.R ω)]
  ring

theorem diag_identity (h : Prescribed s j i) (hv : v.G = 1)
    (ht : Real.exp (-y.s) = s.d i) (k : Grid 4) (ω : Space Ω) :
    diag j i k (K ω) - v.measureAt 1 k ω =
      (Waves.heat (s.d i) k)⁻¹ ^ 2 * Real.exp ((s.r i)^2*(1+frequency k)) *
        (interpolate D (E k) (E k) (K ω) -
          x.target ((D).P (E k)) ((D).P (E k)) ω) := by
  have hy : y.S = (s.d i)^2 := congrArg (·^2) ht
  have hp : 0 < Waves.heat (s.d i) k :=
    cutoffGreenSymbol_pos (sq_pos_of_pos (s.hd i)) (massiveFrequency_pos zero_lt_one k)
  unfold Waves.diag
  dsimp only
  rw [h.probe_eq,←h.left,←h.right,Reference.measureAt,Reference.base_iso,
    ht,target,x.at_face v hv hy]
  change _ - ((Waves.heat (s.d i) k)⁻¹ ^ 2 * read (E k) (E k) (v.R ω)
    - (Waves.heat (s.d i) k)⁻¹) = _
  rw [←diagonal_heat s i k (v.R ω)]
  field_simp
  ring

end Critical.Readout.WaveControl
