import Critical.AnnulusPowerShifted

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {δ Q Y R : ℝ}


def fee16 (A B C T R : ℝ) : ℝ := 65536*A^16*(2*B+C*T*R+C+R)

def cum16 (A B C T R L : ℝ) (k : ℕ) := fee16 A B C T R*(L*(k+1:ℝ))^16

def base16 (w δ K Y : ℝ) : ℝ := w^4 + (δ^16+K)*Y

theorem fee16_nn (A : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    0 ≤ fee16 A B C T R := by unfold fee16; positivity

theorem cum16_nn (A L : ℝ) (k : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    0 ≤ cum16 A B C T R L k :=
  mul_nonneg (fee16_nn A hB hC hT hR) (by positivity)

theorem base16_nn (w δ : ℝ) (hK : 0 ≤ K) (hY : 0 ≤ Y) : 0 ≤ base16 w δ K Y := by
  unfold base16
  positivity

theorem charge16 (hA : 1 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1) (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hq : Q ≤ A^16*T*(R*w^4) + K*Y) (k : ℕ) (L : ℝ) :
    65536*(L*A)^16*((k:ℝ)+1)^16*(B*allowance16 w δ Y) + 65536*L^16*C*Q ≤
      cum16 A B C T R L k * base16 w δ K Y := by
  let V := base16 w δ K Y
  let U := 65536*(L*A)^16*((k:ℝ)+1)^16
  have hv : 0 ≤ V := base16_nn w δ hK hY
  have he : 0 ≤ U := by unfold U; positivity
  have hi : allowance16 w δ Y ≤ 2*V := by
    unfold allowance16 V base16
    linarith only [mul_le_of_le_one_left (by positivity : 0 ≤ w^4) (pow_le_one₀ hδ hu (n:=16)),
      mul_nonneg hK hY,mul_nonneg (by positivity : 0 ≤ δ^16) hY]
  have hw : w^4 ≤ V := le_add_of_nonneg_right (by positivity)
  have hy : K*Y ≤ V := by
    unfold V base16
    linarith only [show 0 ≤ w^4 by positivity,mul_nonneg (by positivity : 0 ≤ δ^16) hY]
  have hj : Q ≤ A^16*(T*R+1)*V := calc
    _ ≤ _ := hq
    _ ≤ A^16*T*(R*V) + 1*V := by
      rw [one_mul]
      exact add_le_add (by gcongr) hy
    _ ≤ A^16*T*(R*V) + A^16*V :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (one_le_pow₀ hA) hv)
    _ = _ := by ring
  have hm : 65536*L^16*A^16 ≤ U := by
    unfold U
    rw [mul_pow,←mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hB) he)
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 65536*L^16*C))).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ C*(T*R+1)*V)
  have h₂ : 0 ≤ U*R*V := by positivity
  rw [show cum16 A B C T R L k = U*(2*B+C*T*R+C+R) by unfold cum16 U fee16; ring]
  change U*(B*(2*V)) + _ ≤ _ * V
  linarith only [h₁,h₂]

end Critical.Shield.Spatial.Quartic
