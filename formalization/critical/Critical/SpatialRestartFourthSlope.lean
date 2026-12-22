import Critical.SpatialRestartFourthPointwise

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}


theorem envelope_suffix {F G : UnitTorus → ℂ} {b : ℝ} {p Z : UnitTorus → ℝ}
    (hb : 0 ≤ b) (hf : ∃ K : ℝ, ∀ x, ‖F x‖ ≤ K)
    (hp : ∀ y, 0 ≤ p y) (hc : ∀ y, window b x y * p y ≤ Real.exp d - 1)
    (h : ∀ y, ‖G y-F y‖ ≤ p y * envelope b 0 F y + Z y)
    (hZ : ∀ y, window b x y * Z y ≤ T) (hT : 0 ≤ T) :
    envelope (2*b) 0 G x ≤ Real.exp d * envelope b 0 F x + T := by
  apply env_le
  intro y
  have hw := window_unit hb x y
  have hn := window_nn b x y
  have hg := (sub_le_iff_le_add.mp (norm_sub_norm_le (G y) (F y))).trans (add_le_add_right (h y) _)
  have hc' : window (2*b) x y * (p y * envelope b 0 F y) ≤
      (Real.exp d - 1) * envelope b 0 F x := by
    rw [window_dbl,mul_mul_mul_comm]
    exact mul_le_mul (hc y) (env_move hb le_rfl hf _ _) (mul_nonneg hn (env_nn hb le_rfl hf _))
      ((mul_nonneg hn (hp y)).trans (hc y))
  have hh : window (2*b) x y * ‖F y‖ + 0 ≤ envelope b 0 F x := by
    rw [window_dbl]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn hw)
      (norm_nonneg _)) _).trans (env_ge hb hf _ _)
  have h₁ := mul_le_mul_of_nonneg_left hg (window_nn (2*b) x y)
  have h₂ : window (2*b) x y * Z y ≤ T := by
    rw [window_dbl,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hZ y) hn).trans (mul_le_of_le_one_left hT hw)
  linarith only [h₁,h₂,hc',hh]

open Classical in
def fine (a : ℕ → ℝ) (p : ℕ → UnitTorus → ℝ) (d R J : ℝ) (x : UnitTorus) (i : ℕ) :=
  if Active a p d R x i then J else 0

theorem fine_nn (a : ℕ → ℝ) (p : ℕ → UnitTorus → ℝ) (d R : ℝ) {J : ℝ}
    (hJ : 0 ≤ J) (x : UnitTorus) (i : ℕ) : 0 ≤ fine a p d R J x i := by
  unfold fine
  split <;> simp [hJ]

theorem sum_fine (a : ℕ → ℝ) (p : ℕ → UnitTorus → ℝ) (d R J : ℝ) (x : UnitTorus) (n : ℕ) :
    (∑ i ∈ Finset.range n, fine a p d R J x i) = ((red n a p d R x).card:ℝ)*J := by
  classical
  unfold fine red
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem price_shift {a : ℕ → ℝ} {p : ℕ → UnitTorus → ℝ} {R J : ℝ}
    (ha : 0 ≤ a i) (hd : 0 ≤ d)
    (hp : ∀ y, 0 ≤ p i y ∧ p i y ≤ Real.exp J - 1)
    (hr : Real.exp (-R) * (Real.exp J - 1) ≤ Real.exp d - 1)
    (x y : UnitTorus) : window (a i) x y * p i y ≤ Real.exp (d + fine a p d R J x i)-1 := by
  have hw := mul_le_of_le_one_left (hp y).1 (window_unit ha x y)
  unfold fine
  split
  · exact (hw.trans (hp y).2).trans (sub_le_sub_right
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left hd)) _)
  · rename_i hn
    rw [add_zero]
    by_cases hy : a i * dist x y ≤ R
    · exact hw.trans (le_of_not_gt fun hh => hn ⟨y,hy,hh⟩)
    · have hv : window (a i) x y ≤ Real.exp (-R) :=
        Real.exp_le_exp.mpr (by linarith only [hy])
      exact (mul_le_mul hv (hp y).2 (hp y).1 (Real.exp_pos _).le).trans hr

end Critical.Shield.Spatial.Quartic
