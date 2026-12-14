import FixedMass.RareActualLaterAdditionMorrey
import FixedMass.RareOrdinaryLaterAdditionZero
import FixedMass.RareRoughPolyChart

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareActualOrdinaryWindowUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem tendsto_actual_centered_ordinary_laterAddition_zero
    {Ω : Type*} [MeasurableSpace Ω] {m : ℝ} (hm : 0 < m)
    (L η : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hη : ∀ i, 0 < η i)
    (W : ℕ → ℕ → UnitTorusOperator) (y : ℕ → EuclideanRealL2)
    (ρ : ℕ → ℕ → ℝ) (hρ : ∀ i n, 0 < ρ i n) (hρLim : ∀ i, Tendsto (ρ i) atTop (𝓝 (η i)))
    (d : ℕ → ℕ → ℕ) (U : ℕ → ℕ → ScreeningPotentialSection Ω)
    (Qstep : ∀ i n, Fin (d i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω × (Fin (d i n+1) → UnitTorusCandidate))
    (hRadius : ∀ i n, (Qstep i n (Fin.last (d i n))).radius = (L n)⁻¹*ρ i n)
    (hSupp : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 (L n) → y n x = 0)
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop, (∫ x in (closedBall 0 M)ᶜ, (y n x)^2) < ε^2) :
    let V (i n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U i n) (Qstep i n) (sample i n) x
    let A (i j n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
      ((((L n)^2 : ℝ)⁻¹ : ℂ) • @rareTransportOperator (L n) (hL₀ n) (W j n-W i n))
    (∀ i, ∀ᶠ n in atTop, W (i+1) n-W i n =
      (physicalScreeningLastJumpSection m hm (U i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M : ℕ, ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:UnitTorus) ((M:ℝ)*(L n)⁻¹), V i n x = 0) →
    ∀ b j, Tendsto (fun n ↦ A b j n (y n)) atTop (𝓝 0) := by
  intro V A hStep hZero
  let r (n : ℕ) := (L n)⁻¹
  let C (i n : ℕ) (x : Coordinates 4) := (r n)^2*V i n (torusProjection4 1 (r n • x))
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (hL₀ n).out
  have hC (i : ℕ) : ∃ K ≥ 0, ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖C i n x‖ ≤ K := by
    refine ⟨8/(η i)^2,by positivity,?_⟩
    filter_upwards [(hρLim i).eventually (Ioi_mem_nhds (half_lt_self (hη i)))] with n hn
    refine .of_forall fun x ↦ ?_
    have hV₀ : 0 ≤ V i n (torusProjection4 1 (r n • x)) := by
      dsimp only [V,physicalScreeningLastJump]
      exact addScreeningPotential_nonneg _ _ _ _ _ _ _
    have hV₁ : V i n (torusProjection4 1 (r n • x)) ≤ 2*((Qstep i n (Fin.last (d i n))).radius)⁻¹^2 := by
      dsimp only [V,physicalScreeningLastJump]
      exact addScreeningPotential_le _ _ _ _ _ _ _
    change ‖(r n)^2*V i n (torusProjection4 1 (r n • x))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hV₀)]
    rw [hRadius i n] at hV₁
    have hInv := inv_anti₀ (half_pos (hη i)) (show η i/2 ≤ ρ i n from hn.le)
    calc
      _ ≤ (r n)^2*(2*(r n*ρ i n)⁻¹^2) := mul_le_mul_of_nonneg_left hV₁ (sq_nonneg _)
      _ = 2*(ρ i n)⁻¹^2 := by field_simp [(hr n).ne',(hρ i n).ne']; ring
      _ ≤ 2*(η i/2)⁻¹^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr (hρ i n).le) hInv 2) (by norm_num)
      _ = _ := by field_simp [(hη i).ne']; ring
  have hZ (i : ℕ) (M : ℝ) : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∈ closedBall 0 M → C i n x = 0 := by
    let J := ⌈max 0 M⌉₊
    have hJ : M ≤ (J:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    filter_upwards [hZero i J] with n hn
    refine .of_forall fun x hx ↦ ?_
    have hP := dist_rareRoughCellProjection_le (hr n).le (0:UnitTorus) x (0:Coordinates 4)
    have hProj : torusProjection4 1 (0:Coordinates 4) = 0 := by
      ext i
      simp [torusProjection4]
    simp only [rareRoughCellProjection,zero_add,smul_zero,hProj,dist_zero_right] at hP
    have hX : torusProjection4 1 (r n • x) ∈ closedBall (0:UnitTorus) ((J:ℝ)*(L n)⁻¹) :=
      mem_closedBall.mpr (by rw [dist_zero_right]; exact hP.trans ((mul_le_mul_of_nonneg_left
        (((dist_zero_right x) ▸ Metric.mem_closedBall.mp hx).trans hJ) (hr n).le).trans_eq (mul_comm _ _)))
    change (r n)^2*V i n (torusProjection4 1 (r n • x)) = 0
    rw [hn _ hX,mul_zero]
  have hProd (i : ℕ) : ∀ᶠ n in atTop, ⇑(A i (i+1) n (y n)) =ᵐ[volume] (fun x ↦ C i n x*y n x) := by
    filter_upwards [hStep i] with n hn
    letI : Fact (0 < L n) := hL₀ n
    change ⇑(rareCenteredRealize ((((L n)^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator (L n) (W (i+1) n-W i n))
      (y n)) =ᵐ[volume] _
    rw [hn]
    exact rareCentered_actualLastJump_coe (L n) hm (U i n) (Qstep i n) (sample i n) (y n) (hSupp n)
  exact tendsto_rareCenteredLaterAddition_zero_of_windows L hL₀ W y C hTight hC hZ hProd

end FixedMass
