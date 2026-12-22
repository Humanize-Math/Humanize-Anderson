import Critical.SpatialRestartFourthOpening

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticDiscountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p U E : ℕ → UnitTorus → ℝ} {d H L A K Y : ℝ} {F : ℕ → Field}

theorem Prices.pick {o : Optic Z β} (h : Prices o t n k p K) (hj : j < n) (hj' : 1 ≤ j)
    (hK : 0 ≤ K) (hp : ∀ x, 0 ≤ p j x ∧ p j x ≤ A)
    (hm : Monotone (fun i => mass (F i))) :
    ∃ (i : ℕ) (D : ℝ) (q : UnitTorus → ℝ), 1 ≤ i ∧ i ≤ j ∧ j-i ≤ k ∧
      0 ≤ D ∧ Integrable q ν ∧ (∀ x, p j x ^ 4 ≤ q x) ∧
      (∀ y, (∫ x, q x * window (slope o t i) x y) ≤ D*(stepRadius t i)^4) ∧
      D*mass (F (i+1)) ≤ A^4 * volumeFee o.ξ o.hi * mass (F 2) + K*mass (F (j+1)) := by
  have hh := volumeFee_pos o.ξ o.hi
  by_cases hk : k < j
  · obtain ⟨q,hq,hv,hw⟩ := h j hj hk
    refine ⟨j-k,K,q,by omega,by omega,by omega,hK,hq,hv,hw,?_⟩
    exact (mul_le_mul_of_nonneg_left (hm (show j-k+1 ≤ j+1 by omega)) hK).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (mass_nn _)))
  refine ⟨1,A^4*volumeFee o.ξ o.hi,fun _ => A^4,le_rfl,hj',by omega,by positivity,
    integrable_const _,fun x => pow_le_pow_left₀ (hp x).1 (hp x).2 4,?_,
    le_add_of_nonneg_right (mul_nonneg hK (mass_nn _))⟩
  intro y
  have he : (fun x => window (slope o t 1) x y) = window (slope o t 1) y := by
    funext x
    unfold window
    rw [dist_comm]
  rw [integral_const_mul,he,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((window_mass o.hi).choose_spec.2 (step_pos t 1) y) (by positivity)

theorem Growth.discount {o : Optic Z β}
    (h : Growth U E n d H) (hd : 0 ≤ d)
    (hu : ∀ i x, 0 ≤ U i x) (he : ∀ l x, 0 ≤ E l x) (hc : ∀ l, Continuous (E l))
    (hj : j < n) (hj' : 1 ≤ j)
    (hL : Real.exp (d*k+H) ≤ L) (hl : 1 ≤ L) (hA : 1 ≤ A)
    (hp : ∀ x, 0 ≤ p j x ∧ p j x ≤ A)
    (hy : ∀ x, ‖diff F j x‖ ≤ p j x * U j x + E j x)
    (hC : 0 ≤ C)
    (hw : ∀ i < n, ∀ x, U i x ^ 4 ≤ C/(stepRadius t i)^4*
      weighted (slope o t i) x (F (i+1)) 4)
    (hK : 0 ≤ K) (hP : Prices o t n k p K)
    (hm : Monotone (fun i => mass (F i)))
    (hb : ∀ l ∈ Finset.Ico 1 (j+1), four (E l)^4 ≤ B) :
    mass (diff F j) ≤ 8*(L*A)^4*((k:ℝ)+1)^4*B +
      8*L^4*C*(A^4 * volumeFee o.ξ o.hi * mass (F 2) + K*mass (F (j+1))) := by
  obtain ⟨i,D,q,hi,hij,hk,_,ht,hq,hz,hh⟩ := hP.pick hj hj' hK hp hm
  have hb' (l) (hl : l ∈ Finset.Ico i (j+1)) : four (E l)^4 ≤ B := by
    obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hl
    exact hb l (Finset.mem_Ico.mpr ⟨hi.trans hl,hu'⟩)
  have hc' := h.integrated hd (hu i) he hc hi hij hj.le hk hL hl hA hp hy hC
    (slope_pos _ _ _).le (step_pos _ _) ht (hw i (hij.trans_lt hj)) hq hz hb'
  rw [mul_assoc (8*L^4*C)] at hc'
  exact hc'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity)))

end Critical.Shield.Spatial.Quartic
