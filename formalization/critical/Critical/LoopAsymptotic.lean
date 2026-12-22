import Critical.LoopMatrix
import Critical.LoopDet

/-! A single constant suffices even for two different anchors.
The leading logarithmic coefficient uses the physical matrix G,
and the lattice sum uses the kinetic reference Q. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

theorem d₀_range : 0 < d₀ ∧ d₀ ≤ 1 := by
  unfold d₀
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [Real.two_le_pi]

def budget (m : UnitTorusMollifier) (L ℓ η B : ℝ) :=
  8*(imageCost+1)*ℓ^2/L^2 + 128*m.radius^2/ℓ^2 + 33*η*(Real.log ℓ+|B|)

theorem identity_part :
    ∃ B : ℝ, ∀ {L ℓ : ℝ}, 0 < L → 8*m.radius ≤ L → 1 ≤ ℓ → 2*ℓ^2 ≤ L^2 →
      |isotropic m L ℓ - d₀ * (Real.log ℓ+B)| ≤
        2*((imageCost+1)/L^2)*ℓ^2 + 32*m.radius^2/ℓ^2 := by
  obtain ⟨b,hb⟩ := finite_torus m
  refine ⟨b/d₀,fun {_ _} hL hx ht hu => ?_⟩
  rw [mul_add,mul_div_cancel₀ _ d₀_range.1.ne']
  have hh := image_nonneg
  exact (hb hL hx ht hu).trans (div_le_self (by positivity) (by nlinarith only [Real.two_le_pi]))

theorem matrix_part :
    ∃ B : ℝ, ∀ {L ℓ η D : ℝ} {Q G : KineticMatrix},
      0 < L → 8*m.radius ≤ L → 1 ≤ ℓ → 2*ℓ^2 ≤ L^2 →
      0 ≤ η → η ≤ 1/32 → matrixCube Q η → matrixCube G η →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ →
      HasSum (lattice m L⁻¹ ((L⁻¹*ℓ)^2) Q) (sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q) ∧
      |sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q - D*(Real.log ℓ+B)| ≤ budget m L ℓ η B := by
  obtain ⟨B,hB⟩ := identity_part m
  refine ⟨B,fun {L ℓ η D Q G} hL hx ht hu he hη hQ hG hd hi ha => ?_⟩
  have hh : η ≤ 1/8 := by linarith only [hη]
  obtain ⟨hs,hz⟩ := sum_compare m he hh hQ hL hx (zero_lt_one.trans_le ht) hu
  have hc := det_coefficient he hη hG hd hi ha
  have hf := combine he hh d₀_range.2 d₀_range.1.le hc (hB hL hx ht hu) hz
  refine ⟨hs,hf.trans ?_⟩
  unfold budget
  have hl := abs_add_le (Real.log ℓ) B
  rw [abs_of_nonneg (Real.log_nonneg ht)] at hl
  apply add_le_add _ (mul_le_mul_of_nonneg_left hl (by positivity))
  exact le_of_eq (by ring)

end Critical.TwoLoop.Return
