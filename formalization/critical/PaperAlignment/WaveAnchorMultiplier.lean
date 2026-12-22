import PaperAlignment.CommonPowerMarked

/-! Three factors of the uniform fourth-root distance are retained
on a singly marked leg. The fourth factor provides the Fourier heat. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorMultiplierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorMultiplierVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

variable {G H : KineticMatrix}

theorem anchor_multiplier (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (hd : 0 ≤ d) (he : ∀ i j, |G i j - H i j| ≤ d^4) (k : Grid 4) :
    |correctionSymbol t (matrixSymbol G k) - correctionSymbol t (matrixSymbol H k)| ≤
      128*d^3/t * Real.exp (-(t/16)*frequency k) := by
  let a := matrixHeat G hG
  let b := matrixHeat H hH
  let x := |correctionSymbol t (a.ω k) - correctionSymbol t (b.ω k)|
  have h₀ : x ≤ 128*d^4/t := power_lipschitz hG hH ht (by positivity) he k
  have h₁ : x ≤ 128/t * Real.exp (-t*(frequency k/4)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (correctionSymbol_pos ht (a.pos k)),abs_of_pos (correctionSymbol_pos ht (b.pos k))]
    refine (add_le_add (half_exp ht a k) (half_exp ht b k)).trans ?_
    rw [←add_mul,←add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) ht.le)
      (Real.exp_pos _).le
  apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by positivity)
  change x^4 ≤ _
  rw [show x^4 = x^3*x by ring]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₀ 3) h₁ (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow (128*d^3/t),←Real.exp_nat_mul,show -t*(frequency k/4) =
    (↑(4:ℕ):ℝ)*(-(t/16)*frequency k) by norm_num; ring]
  ring

theorem anchor_energy (p : Reference y) (hG : matrixCube G (1/8))
    (ha : y.a.ω = matrixSymbol G) (he : 0 ≤ d) (hd : ∀ i j, |G i j - p.G i j| ≤ d^4)
    (hs : 0 < y.S/16) (f : UnitTorusL2) :
    ‖marker p (y.a.shortGreen y.s f)‖ ≤
      128*d^3 * ‖torusFourierHeat (y.S/16) hs.le f‖ := by
  let a (k : Grid 4) : ℂ := ↑((correctionSymbol y.S (y.a.ω k) -
    correctionSymbol y.S (p.heat.ω k))*cutoffGreenSymbol y.S (y.a.ω k))
  refine multiplier_energy (U := marker p * y.a.shortGreen y.s) hs a (by positivity) ?_ ?_ f
  · intro k
    unfold a
    have hu := y.positive
    have hb := anchor_multiplier hG p.cube hu he hd k
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (cutoffGreenSymbol_pos hu (y.a.pos k))]
    have hh : |correctionSymbol y.S (y.a.ω k)-correctionSymbol y.S (p.heat.ω k)| ≤
        128*d^3/y.S*Real.exp (-(y.S/16)*frequency k) := by
      rw [ha]
      exact hb
    refine (mul_le_mul hh (cutoffGreenSymbol_le_time (y.a.pos k))
      (cutoffGreenSymbol_pos hu (y.a.pos k)).le (by positivity)).trans_eq ?_
    field_simp
  intro u k
  unfold marker a
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,RealAxis.HeatSymbol.L,
    shortGreen,map_sub,lp.coeFn_sub,Pi.sub_apply,torusFourierMultiplier_repr,
    show time y.s = y.S from rfl,Complex.ofReal_mul,Complex.ofReal_sub]
  ring


theorem anchor_mark (p : Reference y) (z : Space Ω)
    (hG : matrixCube G (1/8)) (ha : y.a.ω = matrixSymbol G) (he : 0 ≤ d)
    (hd : ∀ i j, |G i j - p.G i j| ≤ d^4) (hs : y.S ≤ 1) (ht : 0 < y.S/16) :
    ProbeBound (marked p z) ht ((4*markCost β)*d^3) := by
  refine ⟨(y.a.shortGreen _).continuous.comp ((marker p).continuous.comp
    ((p.R z).continuous.comp (leg_cont y))),fun f => ?_⟩
  let g := marker p (y.a.shortGreen y.s f)
  have hh : trialSq (marked p z) f = trialSq (fullLeg y) (p.R z g) := by
    simp only [trialSq,marked,y.a.sym_short,marker_sym,measured_sym,g]
  rw [hh,trial_heat,←mul_pow]
  have hS := y.positive
  have hβ := y.pos
  refine (trial_leg y hs _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hg := anchor_energy p hG ha he hd ht f
  refine (mul_le_mul_of_nonneg_left (((p.R z).le_opNorm g).trans
    (mul_le_mul (p.bound z) hg (norm_nonneg _) (by positivity)))
      (by positivity : 0 ≤ 4*Real.exp 1/y.S)).trans_eq ?_
  unfold markCost
  field_simp
  ring

end Critical.Shield.Reset.Comparison
end
