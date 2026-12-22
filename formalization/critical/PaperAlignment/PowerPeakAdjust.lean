import PaperAlignment.PowerPeakGain
noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot (ratioSource)
open Critical.Shield.Method.Vary.Gauge.Board.Green (ratioCold source_freeRatio marked_pairRatio)
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

open private raw_mode from Critical.SpatialKernelAdjust
variable (y : Contact Z β)

def loadVector (t : ℝ) (x : UnitTorus) := (t^2 : ℝ) • ratioSource y x

def freeVector (t : ℝ) (x : UnitTorus) :=
  t • (green y.a y.S (ratioSource y x))


def adapted (t : ℝ) (x : UnitTorus) :=
  loadVector y t x - changeTerm y t (freeVector y t x)
theorem adapt_green (ht : 0 < t) (x : UnitTorus) :
    green y.a t (adapted y t x) = t • freeVector y t x := by
  have he (f : UnitTorusL2) : green y.a t
      (f - (Screen.corr y.a y.S (green y.a y.S f) - Screen.corr y.a t (green y.a y.S f))) =
      green y.a y.S f := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [green_repr _ ht,map_sub,lp.coeFn_sub,Pi.sub_apply,Screen.corr_repr _ ht,
      Screen.corr_repr _ y.positive,green_repr _ y.positive]
    have h₁ := congrArg Complex.ofReal (cutoffGreenSymbol_mul_regularized y.positive (y.a.pos k))
    have h₂ := congrArg Complex.ofReal (cutoffGreenSymbol_mul_regularized ht (y.a.pos k))
    push_cast at h₁ h₂
    let r := (torusOperatorFourierBasis 1).repr f k
    linear_combination -(cutoffGreenSymbol t (y.a.ω k) : ℂ)*r*h₁ +
      (cutoffGreenSymbol y.S (y.a.ω k):ℂ)*r*h₂
  unfold adapted changeTerm loadVector freeVector
  rw [LinearMapClass.map_smul_of_tower,LinearMapClass.map_smul_of_tower,smul_smul,smul_smul,smul_smul,pow_two,← smul_sub,
    ← smul_sub,LinearMapClass.map_smul_of_tower,he]
theorem free_mode (x : UnitTorus) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (green y.a y.S (ratioSource y x)) k =
      (Real.exp (-(y.S*heatRatio)*frequency k):ℂ)*conj (torusOperatorModeFn 1 k x) := by
  rw [green_eq,source_freeRatio,raw_mode]

theorem adjust_green (hw : 0 < w) (hτ : 0 < τ) (x : UnitTorus)
    (Q D : UnitTorusOperator)
    (hq : green y.a (w^2) * Q = cutoffGreen 1 (w^2) zero_lt_one (sq_pos_of_pos hw))
    (hd : ∀ u k, (torusOperatorFourierBasis 1).repr (D u) k =
      (gain y.S (w^2) τ k:ℂ)*(torusOperatorFourierBasis 1).repr u k) :
    adapted y (w^2) x = Q (cutoff hw (angle_pos hτ) x + D (cutoff hw reserve_pos x)) := by
  let G := cutoffGreen 1 (w^2) zero_lt_one (sq_pos_of_pos hw)
  have hc f : G (D f) = D (G f) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold G
    rw [cutoffGreen_repr,hd,hd,cutoffGreen_repr,mul_left_comm]
  have hv {σ : ℝ} (h : 0 < σ) :
      G (cutoff hw h x) =
        ((w^4:ℝ):ℂ) • physicalHeatVector (mul_pos (sq_pos_of_pos hw) h) x := by
    unfold G
    rw [Point.High.cutoff,map_smul,cutoffGreen_rarePhysicalCutoffHeatProbe]
  apply green_inj _ (sq_pos_of_pos hw)
  rw [adapt_green _ (sq_pos_of_pos hw),← ContinuousLinearMap.mul_apply,hq]
  change _ = G _
  rw [map_add,hc,hv,hv,freeVector,smul_smul,show w^2*w^2 = w^4 by ring,
    ← Complex.coe_smul,map_smul,← smul_add]
  apply congrArg (((w^4:ℝ):ℂ) • ·)
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [free_mode,map_add,lp.coeFn_add,Pi.add_apply,hd,raw_mode,raw_mode,← mul_assoc,
    ← add_mul,← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 2
  rw [gain,sub_mul,← Real.exp_add,← Real.exp_add]
  ring_nf


end Critical.Shield.Spatial.PulsePeak
end
