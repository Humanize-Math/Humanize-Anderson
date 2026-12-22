import Critical.SpatialRestartFourthIntegrate

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticTotalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


variable {U E : ℕ → UnitTorus → ℝ} {d H L A : ℝ}

theorem Growth.total (h : Growth U E n d H) (hd : 0 ≤ d)
    (hu : 0 ≤ U i x) (he : ∀ l, 0 ≤ E l x)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hk : j-i ≤ k)
    (hL : Real.exp (d*k+H) ≤ L) (hl : 1 ≤ L) (hA : 1 ≤ A)
    {p : ℝ} {y : ℂ} (hp : 0 ≤ p) (hp' : p ≤ A) (hy : ‖y‖ ≤ p * U j x + E j x) :
    ‖y‖ ≤ L*p*U i x + L*A*(∑ l ∈ Finset.Ico i (j+1), E l x) := by
  have hn : 0 ≤ L := zero_le_one.trans hl
  have h₁ := h.across hd hu he hi hij hj hk hL
  have h₂ : p*L ≤ L*A := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hp' hn
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (Finset.sum_nonneg (s:=Finset.Ico i j) (f:=fun l => E l x) fun _ _ => he _)
  have h₄ : E j x ≤ L*A*E j x :=
    le_mul_of_one_le_left (he _) (one_le_mul_of_one_le_of_one_le hl hA)
  rw [Finset.sum_Ico_succ_top hij]
  linarith only [hy,mul_le_mul_of_nonneg_left h₁ hp,h₃,h₄]

theorem Growth.integrated {p q : UnitTorus → ℝ} {F : Field} {K : ℝ}
    (h : Growth U E n d H) (hd : 0 ≤ d)
    (hu : ∀ x, 0 ≤ U i x) (he : ∀ l x, 0 ≤ E l x) (hc : ∀ l, Continuous (E l))
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hk : j-i ≤ k)
    (hL : Real.exp (d*k+H) ≤ L) (hl : 1 ≤ L) (hA : 1 ≤ A)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ A) (hy : ∀ x, ‖F x‖ ≤ p x * U j x + E j x)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hm : Integrable q ν)
    (hw : ∀ x, U i x ^ 4 ≤ C/s^4*weighted a x f 4)
    (hq : ∀ x, p x^4 ≤ q x)
    (hz : ∀ y, (∫ x, q x * window a x y) ≤ K*s^4)
    (hb : ∀ l ∈ Finset.Ico i (j+1), four (E l)^4 ≤ B) :
    mass F ≤ 8*(L*A)^4*((k:ℝ)+1)^4*B + 8*L^4*C*K*mass f := by
  have he' : Continuous (fun x => ∑ l ∈ Finset.Ico i (j+1), E l x) :=
    continuous_finset_sum _ (fun i _ => hc i)
  have hn := mul_nonneg (zero_le_one.trans hl) (zero_le_one.trans hA)
  refine (Quartic.integrated (continuous_const.mul he') hC ha hs hm hw hq hz
    (fun x => h.total hd (hu x) (fun l => he l x) hi hij hj hk hL hl hA
      (hp x).1 (hp x).2 (hy x))).trans (add_le_add ?_ le_rfl)
  rw [four_scale he' hn, mul_pow,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (four_range hc hij hk hb)
    (by positivity : 0 ≤ 8*(L*A)^4)).trans_eq (by ring)

end Critical.Shield.Spatial.Quartic
