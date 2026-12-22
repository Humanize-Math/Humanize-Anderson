import Critical.AnnulusPowerCharge

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def Prices16 (o : Optic Z β) (t : ℝ) (n k : ℕ) (p : ℕ → UnitTorus → ℝ) (J K : ℝ) :=
  ∀ j < n, k < j → ∃ q : UnitTorus → ℝ, Integrable q ν ∧
    (∀ x, 0 ≤ q x ∧ (J < p j x → p j x^16 ≤ q x)) ∧
    ∀ y, (∫ x, q x * window (slope o t (j-k)) x y) ≤ K*(stepRadius t (j-k))^4

structure Bounds16 (o : Optic Z β) (F : ℕ → Field)
    (U E p : ℕ → UnitTorus → ℝ) (t : ℝ) (n k : ℕ) (A B C R L δ : ℝ) : Prop where
  limit : 1 ≤ A
  error : 0 ≤ B
  smooth : 0 ≤ C
  first : 0 ≤ R
  cap : 1 ≤ L
  loss : 0 ≤ δ
  small : δ ≤ 1
  start : mass16 (F 2) ≤ R * (Real.exp t)^4
  monotone : Monotone (fun i => mass16 (F i))
  field : ∀ i x, ‖F i x‖ ≤ U i x
  extra : ∀ i x, 0 ≤ E i x
  cont : ∀ i, Continuous (E i)
  growth : ∃ d H, 0 ≤ d ∧ Real.exp (d*k+H) ≤ L ∧ Growth U E n d H
  main : ∀ i < n, ∀ x, U i x ^ 16 ≤ C/(stepRadius t i)^4 *
    weighted (slope o t i) x (F (i+1)) 16
  price : ∀ i x, 0 ≤ p i x ∧ p i x ≤ A-1
  change : ∀ i < n, 1 ≤ i → ∀ x, ‖diff F i x‖ ≤ p i x * U i x + E i x
  tail : ∀ i < n, 1 ≤ i → sixteen (E i)^16 ≤ B*allowance16 (width t i) δ (mass16 (F i))

theorem width16_decrease (hij : i ≤ j) :
    width t j ≤ width t i := by
  refine le_of_sq_le_sq ?_ (width_pos _ _).le
  rw [width_sq,width_sq]
  unfold stage
  gcongr
  all_goals first | positivity | norm_num

theorem width16_geometric (t : ℝ) (i : ℕ) :
    width t (i+1)^4 ≤ ((999/1000:ℝ)^i)^8 * (Real.exp t)^4 := by
  rw [show ((999/1000:ℝ)^i)^8 = ((999/1000:ℝ)^8)^i by rw [←pow_mul, Nat.mul_comm i 8,pow_mul]]
  have h : (1/16:ℝ)^i ≤ ((999/1000:ℝ)^8)^i :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,width_sq,stage,two_mul t,Real.exp_add,pow_succ (4:ℝ) i]
  rw [show (1/16:ℝ)^i = 1/(4^i)^2 by
    rw [show (16:ℝ) = 4^2 by norm_num,div_pow,one_pow,←pow_mul,Nat.mul_comm 2 i,pow_mul]]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 4*((Real.exp t)^4*((4:ℝ)^i)^2) := by ring
    _ ≤ 16*((Real.exp t)^4*((4:ℝ)^i)^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end Critical.Shield.Spatial.Quartic
