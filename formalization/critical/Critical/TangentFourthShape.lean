import Critical.StaySums
import FixedMass.PhysicalModeLipschitz
import FixedMass.MicroscopicNoiseLocality
import PAM4D.TestedStationaryCumulant
import Critical.LoopHaar

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthShapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

/-- The order of the forward differences is the order of the list. -/
def diff {E : Type*} [Sub E] (d : I) (f : I → E) (k : I) := f (k+d)-f k

def iter {E : Type*} [Sub E] : List I → (I → E) → (I → E)
  | [], f => f
  | d :: ds, f => iter ds (diff d f)

def shift {E : Type*} (d : I) (f : I → E) (k : I) := f (k+d)

def cost (d : I) : ℝ := torusOperatorModeLipschitzConstant d

theorem cost_nonneg (d : I) : 0 ≤ cost d := NNReal.coe_nonneg _

theorem cost_neg (d : I) : cost (-d) = cost d := by
  simp [cost,torusOperatorModeLipschitzConstant]

theorem cost_le (k : I) : cost k ≤ 4 * Real.sqrt (frequency k) := by
  change (∑ i, 2 * Real.pi * |(k i : ℝ)|) ≤ _
  calc
    _ ≤ ∑ _ : Fin 4, Real.sqrt (frequency k) := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply Real.le_sqrt_of_sq_le
      have hh := Finset.single_le_sum (f := fun j : Fin 4 => (gridPoint (2*Real.pi/1) k j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      simpa only [frequency,gridPoint,div_one,mul_pow,sq_abs] using hh
    _ = _ := by simp

local notation "χ" => compactTorusCharacter 1

theorem character (k : I) (x : UnitTorus) : χ k x = conj (torusOperatorModeFn 1 k x) := by
  have he := torusOperatorModeFn_sub (L := 1) k x x
  have h₀ : torusOperatorModeFn 1 k 0 = 1 := by simp [torusOperatorModeFn]
  rw [sub_self,h₀] at he
  have hu : ‖torusOperatorModeFn 1 k x‖ = 1 := by
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  apply mul_left_cancel₀ (show torusOperatorModeFn 1 k x ≠ 0 from norm_ne_zero_iff.mp
    (by rw [hu];norm_num))
  rw [← he,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  norm_num

theorem character_cost (d : I) (x : UnitTorus) : ‖χ d x - 1‖ ≤ cost d * dist x 0 := by
  have h := (lipschitzWith_torusOperatorModeFn d).dist_le_mul x 0
  have h₀ : torusOperatorModeFn 1 d 0 = 1 := by simp [torusOperatorModeFn]
  rw [h₀,dist_eq_norm] at h
  rw [character,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
  exact h

theorem χ_cont (k : I) : Continuous (χ k) := by
  simp_rw [funext (character k)]
  exact Complex.continuous_conj.comp (continuous_unitTorusOperatorModeFn k)

/-- A modulated density with bounded support and one and two norm budgets. -/
structure Shape (ε R D T : ℝ) (F : I → ℂ) : Prop where
  size : 0 ≤ T
  radius : 0 ≤ R
  cap : 0 ≤ D
  witness : ∃ f : UnitTorus → ℂ, Continuous f ∧ (∀ k, F k = ∫ y, f y * χ k y) ∧
    (∀ y, ε*R < dist y 0 → f y = 0) ∧ (∫ y, ‖f y‖) ≤ T ∧
      ∀ y, ‖f y‖ ≤ D*T/ε^4

theorem Shape.shift (h : Shape ε R D T F) (d : I) : Shape ε R D T (shift d F) := by
  refine ⟨h.size,h.radius,h.cap,?_⟩
  obtain ⟨f,hf,he,hs,hi,hb⟩ := h.witness
  refine ⟨fun y => f y * χ d y,hf.mul (χ_cont d),?_,?_,?_,?_⟩
  · intro k
    rw [Fourth.shift,he]
    simp_rw [compactTorusCharacter_add_modes]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  · intro y hy
    simp only [hs y hy,zero_mul]
  · simp only [norm_mul,compactTorusCharacter_norm,mul_one];exact hi
  · simp only [norm_mul,compactTorusCharacter_norm,mul_one];exact hb

theorem Shape.diff (h : Shape ε R D T F) (hp : 0 < ε) (d : I) :
    Shape ε R D (cost d * (ε*R) * T) (diff d F) := by
  have hc := cost_nonneg d
  have hh := h.radius
  refine ⟨mul_nonneg (by positivity) h.size,hh,h.cap,?_⟩
  obtain ⟨f,hf,he,hs,hi,hb⟩ := h.witness
  let g (y : UnitTorus) := f y * (χ d y - 1)
  have hg : Continuous g := hf.mul ((χ_cont d).sub continuous_const)
  have hn (y : UnitTorus) : ‖g y‖ ≤ cost d * (ε*R) * ‖f y‖ := by
    by_cases hy : ε*R < dist y 0
    · simp [g,hs y hy]
    unfold g
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((character_cost d y).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt hy) hc)) (norm_nonneg _)
  refine ⟨g,hg,?_,fun y hy => by simp [g,hs y hy],?_,?_⟩
  · intro k
    have hu (j : I) := (hf.mul (χ_cont j)).integrable_of_hasCompactSupport
      (μ := ν) (HasCompactSupport.of_compactSpace _)
    rw [Fourth.diff,he,he,← integral_sub (hu _) (hu _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [compactTorusCharacter_add_modes]
    unfold g
    ring
  · refine (integral_mono (hg.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((hf.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) hn).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  · intro y
    exact (hn y).trans ((mul_le_mul_of_nonneg_left (hb y) (by positivity :
      0 ≤ cost d * (ε*R))).trans_eq (by ring))

end Critical.TwoLoop.Return.Difference.Fourth

