import FixedMass.PhysicalInverseLocalDamping

/-! Kernel support and the two cube enlargements for periodic cutoffs. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sqrt_unitCutoffGauge_projection (z₀ : UnitTorus) {r : ℝ} (hr : 0 < r)
    (x : Coordinates 4) (j : Fin 4) :
    Real.sqrt (unitCutoffGauge z₀ r (torusProjection4 1 x) j) =
      |Real.sin (Real.pi * (x j - torusRepresentative4 1 z₀ j))| / r := by
  rw [unitCutoffGauge_projection, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hr.le]

/-- The square-root periodic gauge obeys a triangle inequality, in each
coordinate separately. -/
theorem sqrt_unitCutoffGauge_triangle (z₀ z y : UnitTorus) {r : ℝ} (hr : 0 < r) (j : Fin 4) :
    Real.sqrt (unitCutoffGauge z₀ r z j) ≤
      Real.sqrt (unitCutoffGauge z₀ r y j) + Real.sqrt (unitCutoffGauge y r z j) := by
  let x := torusRepresentative4 1 z
  have hx : torusProjection4 1 x = z := torusProjection4_representative 1 z
  have hZ := sqrt_unitCutoffGauge_projection z₀ hr x j
  have hY := sqrt_unitCutoffGauge_projection z₀ hr (torusRepresentative4 1 y) j
  have hYZ := sqrt_unitCutoffGauge_projection y hr x j
  rw [hx] at hZ hYZ
  rw [torusProjection4_representative] at hY
  rw [hZ, hY, hYZ, ← add_div]
  apply div_le_div_of_nonneg_right _ hr.le
  let a := Real.pi * (torusRepresentative4 1 y j - torusRepresentative4 1 z₀ j)
  let b := Real.pi * (x j - torusRepresentative4 1 y j)
  rw [show Real.pi * (x j - torusRepresentative4 1 z₀ j) = a + b by dsimp only [a,b]; ring, Real.sin_add]
  calc
    _ ≤ |Real.sin a * Real.cos b| + |Real.cos a * Real.sin b| := abs_add_le _ _
    _ = |Real.sin a| * |Real.cos b| + |Real.cos a| * |Real.sin b| := by rw [abs_mul, abs_mul]
    _ ≤ |Real.sin a| + |Real.sin b| := add_le_add
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

theorem unitCutoffGauge_symm (z₀ z : UnitTorus) (r : ℝ) (j : Fin 4) :
    unitCutoffGauge z₀ r z j = unitCutoffGauge z r z₀ j := by
  conv_lhs =>
    rw [← torusProjection4_representative 1 z, unitCutoffGauge_projection]
  conv_rhs =>
    rw [← torusProjection4_representative 1 z₀, unitCutoffGauge_projection]
  rw [show Real.pi * (torusRepresentative4 1 z₀ j - torusRepresentative4 1 z j) =
    -(Real.pi * (torusRepresentative4 1 z j - torusRepresentative4 1 z₀ j)) by ring,
    Real.sin_neg, neg_sq]

theorem unitCutoffGauge_sub (z y : UnitTorus) (r : ℝ) (j : Fin 4) :
    unitCutoffGauge (0 : UnitTorus) r (z - y) j = unitCutoffGauge y r z j := by
  simp only [unitCutoffGauge, Pi.sub_apply, Pi.zero_apply, sub_zero]

theorem unitCutoffGauge_nonneg (z₀ z : UnitTorus) (r : ℝ) (j : Fin 4) :
    0 ≤ unitCutoffGauge z₀ r z j := by
  rw [← torusProjection4_representative 1 z, unitCutoffGauge_projection]
  positivity

/-- A compactly supported periodic kernel places the mollified indicator
in the required plateau and support regions. The radii of the two larger
cubes depend only on the rescaled support radius of the kernel. -/
theorem exists_localTransferGeometry_gaugeSupportedMollifier
    (z₀ : UnitTorus) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {r : ℝ}, 0 < r → ∀ (κ : C(UnitTorus, ℝ)), (∀ x, 0 ≤ κ x) → (∫ x, κ x) = 1 →
        (∀ x, κ x ≠ 0 → x ∈ unitGaugeCube 0 r c) →
        let B := unitGaugeCube z₀ r ((Real.sqrt (7 * a) + Real.sqrt c) ^ 2)
        let E := unitGaugeCube z₀ r ((Real.sqrt (7 * a) + 2 * Real.sqrt c) ^ 2)
        ∃ G : LocalTransferGeometry r K, G.region = E ∧
          G.d = unitTorusMollifiedIndicator κ B (measurableSet_unitGaugeCube _ _ _) ∧
          ∀ x ∈ unitGaugeCube z₀ r a, G.χ x = 0 ∧ G.θ x = 0 := by
  obtain ⟨K,hK,hExists⟩ := exists_localTransferGeometry_mollifiedIndicator z₀ ha
  refine ⟨K,hK,?_⟩
  intro r hr κ hκ hMass hSupport
  let b := Real.sqrt (7 * a) + Real.sqrt c
  let e := b + Real.sqrt c
  let B := unitGaugeCube z₀ r (b ^ 2)
  let E := unitGaugeCube z₀ r (e ^ 2)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hE := measurableSet_unitGaugeCube z₀ r (e ^ 2)
  have hB := measurableSet_unitGaugeCube z₀ r (b ^ 2)
  have hOne (x : UnitTorus) (hx : x ∈ unitGaugeCube z₀ r (7 * a))
      (y : UnitTorus) (hy : κ (x - y) ≠ 0) : y ∈ B := by
    intro j
    have hG := hSupport (x - y) hy j
    rw [unitCutoffGauge_sub, unitCutoffGauge_symm] at hG
    exact ((Real.sqrt_le_iff).1
      ((sqrt_unitCutoffGauge_triangle z₀ y x hr j).trans
        (add_le_add (Real.sqrt_le_sqrt (hx j)) (Real.sqrt_le_sqrt hG)))).2
  have hOff (x : UnitTorus) (hx : x ∉ E) (y : UnitTorus) (hy : y ∈ B) :
      κ (x - y) = 0 := by
    by_contra hκ'
    apply hx
    intro j
    have hG := hSupport (x - y) hκ' j
    rw [unitCutoffGauge_sub] at hG
    have hY := Real.sqrt_le_sqrt (hy j)
    rw [Real.sqrt_sq hb] at hY
    exact ((Real.sqrt_le_iff).1
      ((sqrt_unitCutoffGauge_triangle z₀ x y hr j).trans
        (add_le_add hY (Real.sqrt_le_sqrt hG)))).2
  obtain ⟨G,hGE,hGd,hG0⟩ := hExists hr E B hE hB κ hκ hMass hOff hOne
  have hEq : e = Real.sqrt (7 * a) + 2 * Real.sqrt c := by dsimp only [e, b]; ring
  exact ⟨G,hGE.trans (congrArg (fun s => unitGaugeCube z₀ r (s ^ 2)) hEq),hGd,hG0⟩

end FixedMass
