import PaperAlignment.WaveAnchorRate
import PaperAlignment.WaveAnchorPrepared
import PaperAlignment.WaveAverageSreal

/-! One physical sample and one mesh. The entrywise ten-direction
kinetic error after changing the reference matrix is o(1/N) with a
fixed power gain, uniformly in the choice of the measured section. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorRecordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorRecordVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

theorem recorded_kinetic (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H J : ℝ) :
    ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := recordContact W φ m p r h ht hp hd u
      u.s = 2*β*N → matrixCube p.G (H/N) →
      Arc.Entries (supply P) 2 (peeling (-u.s)) (Real.exp (-u.s)) y.field
        (J*Arc.Scale.price N 2) →
      ∀ v : Reference y, v.G = 1 → ∀ i j,
        |v.fixedTensor (Shield.law P) i j - (p.G + TwoLoop.Physical.matrix (diagonalMean P y)) i j| ≤
          1*N^(-(1/20:ℝ))/N := by
  obtain ⟨C,γ,hC,hγ,h⟩ := prepared_decay (Ω := Ω) q.beta
  obtain ⟨A,_,hc⟩ := collar_exists hγ
  obtain ⟨E,_,he⟩ := Arc.convolution
  have hb := q.beta
  filter_upwards [anchor_scale β E J H,pair_rate hγ β C A,
    eventually_ge_atTop (2*Real.pi/(2*β)),eventually_gt_atTop (0:ℝ)] with N hm hr hl hn
  intro p r h₀ ht hp hd u y hs hG hE v hv i j
  obtain ⟨hd₀,hd₁,hd₂,hX,hR,hx,hz⟩ := hm
  let w := Real.exp (-u.s)
  have hw : 0 < w := Real.exp_pos _
  have hu : w ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hs]; exact neg_nonpos.mpr (by positivity))
  have hk : 2*Real.pi*w ≤ 1 := by
    unfold w
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul,hs]
    have hh := (div_le_iff₀ (by positivity : 0 < 2*β)).mp hl
    linarith only [hh,Real.add_one_le_exp (2*β*N)]
  have hc' := matrixCube_of_upper p.symm p.cube
  have ha : y.a = matrixHeat p.G hc' := rfl
  have hs' : y.S = w^2 := rfl
  have hu' : y.S ≤ 1 := pow_le_one₀ hw.le hu
  obtain ⟨hh,hh'⟩ := h hw hu hk hc' ha hs' (recorded_prepared W φ m p r h₀ ht hp hd u) q.short
  have hm' : matrixCube p.G (meshRoot N ^4) := fun i j => (hG i j).trans hd₂
  exact pair_tensor v q.short P hv hc' ha p.symm hC hh hh' hw hs' hu' hr.1 hc hX hR hd₀ hd₁ hm'
    (he hw) hE (recorded_real W φ m p r h₀ ht hp hd u v) hx hz hr.2 i j

end Critical.Shield.Reset.Comparison
end
