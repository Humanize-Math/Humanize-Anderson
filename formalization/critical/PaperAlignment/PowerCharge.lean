import PaperAlignment.PowerBoundary

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment Powers
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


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




variable {δ Q Y R : ℝ}


def feeEven (A B C T R : ℝ) : ℝ := 2^(order eP)*A^(order eP)*(2*B+C*T*R+C+R)

def cumEven (A B C T R L : ℝ) (k : ℕ) := feeEven eP A B C T R*(L*(k+1:ℝ))^(order eP)

def baseEven (w δ K Y : ℝ) : ℝ := w^4 + (δ^(order eP)+K)*Y

theorem feeEven_nn (A : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    0 ≤ feeEven eP A B C T R := by
      have := (order_even eP).pow_nonneg A
      unfold feeEven
      positivity

theorem cumEven_nn (A L : ℝ) (k : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    0 ≤ cumEven eP A B C T R L k :=
  mul_nonneg (feeEven_nn eP A hB hC hT hR) ((order_even eP).pow_nonneg _)

theorem baseEven_nn (w δ : ℝ) (hK : 0 ≤ K) (hY : 0 ≤ Y) : 0 ≤ baseEven eP w δ K Y := by
  have := (order_even eP).pow_nonneg δ
  unfold baseEven
  positivity

theorem chargeEven (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hq : Q ≤ A^(order eP)*T*(R*w^4) + K*Y) (k : ℕ) (L : ℝ) :
    2^(order eP)*(L*A)^(order eP)*((k:ℝ)+1)^(order eP)*(B*allowanceEven eP w δ Y) + 2^(order eP)*L^(order eP)*C*Q ≤
      cumEven eP A B C T R L k * baseEven eP w δ K Y := by
  let V := baseEven eP w δ K Y
  let U := 2^(order eP)*(L*A)^(order eP)*((k:ℝ)+1)^(order eP)
  have hv : 0 ≤ V := baseEven_nn eP w δ hK hY
  have hL := (order_even eP).pow_nonneg L
  have hLA := (order_even eP).pow_nonneg (L*A)
  have he : 0 ≤ U := by unfold U; positivity
  have hi : allowanceEven eP w δ Y ≤ 2*V := by
    unfold allowanceEven V baseEven
    linarith only [mul_le_of_le_one_left (by positivity : 0 ≤ w^4) (pow_le_one₀ hδ hu (n:=(order eP))),
      mul_nonneg hK hY,mul_nonneg (by positivity : 0 ≤ δ^(order eP)) hY]
  have hw : w^4 ≤ V := le_add_of_nonneg_right (by positivity)
  have hy : K*Y ≤ V := by
    unfold V baseEven
    linarith only [show 0 ≤ w^4 by positivity,mul_nonneg (by positivity : 0 ≤ δ^(order eP)) hY]
  have hj : Q ≤ A^(order eP)*(T*R+1)*V := calc
    _ ≤ _ := hq
    _ ≤ A^(order eP)*T*(R*V) + 1*V := by
      rw [one_mul]
      exact add_le_add (by gcongr) hy
    _ ≤ A^(order eP)*T*(R*V) + A^(order eP)*V :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (one_le_pow₀ hA) hv)
    _ = _ := by ring
  have hm : 2^(order eP)*L^(order eP)*A^(order eP) ≤ U := by
    unfold U
    rw [mul_pow,←mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hB) he)
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2^(order eP)*L^(order eP)*C))).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ C*(T*R+1)*V)
  have h₂ : 0 ≤ U*R*V := by positivity
  rw [show cumEven eP A B C T R L k = U*(2*B+C*T*R+C+R) by unfold cumEven U feeEven; rw [mul_pow,mul_pow]; ring]
  change U*(B*(2*V)) + _ ≤ _ * V
  linarith only [h₁,h₂]

end Critical.Shield.Spatial.Quartic


