import Critical.AnnulusPowerRatio

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highCarryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




def carried16 (o : Optic Z β) (Y P D : ℝ) := Y+P+(1+6*o.C)*D

def flux16 (o : Optic Z β) (T C : ℝ) := ripple16 o C + 64*T*light16 o

theorem flux16_nn (o : Optic Z β) (hT : 0 ≤ T) (C : ℝ) : 0 ≤ flux16 o T C := by
  have hh := zero_lt_one.trans_le (light16_large o)
  have := ripple16_pos o C
  unfold flux16
  positivity

theorem carried16_base {Y P D : ℝ} (o : Optic Z β)
    (hY : 0 ≤ Y) (hp : 0 ≤ P) (hd : 0 ≤ D) :
    Y ≤ carried16 o Y P D ∧ P ≤ carried16 o Y P D ∧
      light16 o * P + D ≤ light16 o * carried16 o Y P D := by
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 6) o.hc
  have he := mul_nonneg hc hd
  have hl := light16_large o
  unfold carried16
  refine ⟨by linarith, by linarith, ?_⟩
  have hf : 0 ≤ light16 o := zero_le_one.trans hl
  linarith only [mul_le_mul_of_nonneg_right hl hd,mul_nonneg hf hY,mul_nonneg hf he]

theorem flux16_transfer {Y P D U J Q : ℝ} (o : Optic Z β)
    (hτ : 0 < τ) (hT : 0 ≤ T) (hY : 0 ≤ Y) (hp : 0 ≤ P) (hd : 0 ≤ D)
    (hq : Q ≤ J + T*U/τ) (hj : J ≤ ripple16 o C*(fade16 l*Y))
    (hu : U ≤ s^2*(light16 o*P+D)) (hw : s^2 ≤ 64*τ*fade16 l) :
    Q ≤ flux16 o T C * fade16 l * carried16 o Y P D := by
  obtain ⟨h₁,_,h₂⟩ := carried16_base o hY hp hd
  have h₃ := ripple16_pos o C
  have h₄ := fade16_nn l
  have h₅ := hY.trans h₁
  have h₆ := zero_lt_one.trans_le (light16_large o)
  refine hq.trans ((add_le_add (hj.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ h₄) h₃.le))
    (show T*U/τ ≤ T*(64*τ*fade16 l*(light16 o * carried16 o Y P D))/τ from ?_)).trans_eq ?_)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hu.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hw (by positivity)))) hT) hτ.le
  · unfold flux16
    field_simp
    ring

end Critical.Shield.Spatial.Quartic
