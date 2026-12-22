import Critical.ModulationCollect
import Critical.TangentFourthSum

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockBornFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {g : ℝ} {Q : KineticMatrix}
  (y : Contact Ω δ)

def direct (g : ℝ) (z : Ω) : Op := y.a.shortGreen y.s * freeNoise φ W i g z

structure Charges (E : Set Ω) (g c w A T : ℝ) : Prop where
  unit : T ≤ 1
  wave : Waves W 4 w (A*Real.sqrt T) (direct φ W i y g)
  sparse : Rows P E 2 4 w (T^2/y.S)
    (fun z => (y.bare z-freeNoise φ W i g z+massDrift c)*(1+direct φ W i y g z))
  repeated : Rows P E 2 4 w (Real.sqrt (noiseCost φ)*A*T/y.S)
    (fun z => freeNoise φ W i g z*direct φ W i y g z)

theorem direct_waves (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2)
    (hc : 0 ≤ C) (hm : Oscillates w (C*y.S) (y.a.shortGreen y.s))
    (ha : A = amplitudeSq i y.S g) :
    Waves W 4 w (C*Real.sqrt (energyPrice φ)*Real.sqrt A) (direct φ W i y g) := by
  have ht := y.positive
  have hn : 0 ≤ energyPrice φ := sq_nonneg _
  have hn' : 0 ≤ g^2*(energyPrice φ/i.ε^4) := by positivity
  have hx : C*y.S*Real.sqrt (g^2*(energyPrice φ/i.ε^4)) =
      C*Real.sqrt (energyPrice φ)*Real.sqrt A := by
    have ha₀ : 0 ≤ A := by rw [ha,amplitudeSq]; positivity
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hn',mul_pow (C*Real.sqrt _),Real.sq_sqrt ha₀,
      mul_pow C (Real.sqrt _),Real.sq_sqrt hn,ha,amplitudeSq]
    ring
  rw [← hx]
  exact born φ W i (translated_short y h hy) hm hi g

theorem charges {l : ℕ} {Y : ℕ → Ω → Op} {a b c : ℝ}
    (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2) (hw : 0 ≤ w)
    (hc : 0 ≤ C) (hm : Oscillates w (C*y.S) (y.a.shortGreen y.s))
    (hA : A = C*Real.sqrt (energyPrice φ)) (ht : B = amplitudeSq i y.S g) (ht' : B ≤ 1)
    (hs : Scattered P 4 w a X) (hl : ∀ j < l, Scattered P 4 w b (Y j))
    (he : ∀ z, (y.S:ℂ) • (y.bare z-freeNoise φ W i g z+massDrift c) =
      X z - ∑ j ∈ Finset.range l, Y j z)
    (hf : trialFee a (4*A*Real.sqrt B) + l*trialFee b (4*A*Real.sqrt B) ≤ B^2) :
    Charges φ W i y E g c w A B := by
  have hv : Waves W 4 w (A*Real.sqrt B) (direct φ W i y g) := by
    rw [hA]
    exact direct_waves φ W i y h hy hi hc hm ht
  refine ⟨ht',hv,(Rows.insertion y.positive hw hv hs hl he).increase hw ?_,?_⟩
  · apply div_le_div_of_nonneg_right _ y.positive.le
    unfold trialFee at hf
    convert hf using 1
    ring
  · have hb : 0 ≤ B := by rw [ht,amplitudeSq]; positivity
    have hu := hv.retest (E := E) φ i h hi y.positive g
    rw [← ht] at hu
    refine hu.increase hw (le_of_eq ?_)
    rw [← Real.sq_sqrt hb]
    rw [Real.sqrt_sq (Real.sqrt_nonneg B)]
    ring


end Critical.Trajectory.FirstContact.Outer.Block

