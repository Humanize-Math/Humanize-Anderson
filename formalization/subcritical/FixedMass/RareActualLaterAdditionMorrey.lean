import FixedMass.RareCenteredLaterAdditionMorrey
import FixedMass.RareCenteredScaledMultiplication
import FixedMass.RareMarkedPhysicalMorreyNorm
import FixedMass.PhysicalJumpCellDecomposition

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareActualLaterAdditionUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem rareCentered_actualLastJump_coe
    {Ω : Type*} [MeasurableSpace Ω] (L : ℝ) [Fact (0 < L)] {m : ℝ} (hm : 0 < m)
    {n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (sample : Ω × (Fin (n+1) → UnitTorusCandidate)) (y : EuclideanRealL2)
    (hSupp : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → y x = 0) :
    let T := (physicalScreeningLastJumpSection m hm U q).operator sample
    let V := physicalScreeningLastJump m hm U q sample
    ⇑(rareCenteredRealize (((L^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator L T) y) =ᵐ[volume]
      (fun x ↦ (L⁻¹)^2*V (torusProjection4 1 (L⁻¹ • x))*y x) := by
  intro T V
  let S := physicalScreeningLastJumpSection m hm U q
  have hT (f : UnitTorusL2) : ⇑(T f) =ᵐ[(volume : Measure UnitTorus)]
      (fun x ↦ (V x:ℂ)*f x) := by
    have hh := S.operator_coe sample f
    exact hh.trans (.of_forall fun x ↦ by
      change ((S.value (sample,x):ℝ):ℂ)*f x = (V x:ℂ)*f x
      rw [show S.value (sample,x) = V x from physicalScreeningLastJumpSection_value m hm U q sample x])
  have hh := rareCenteredScaledMultiplication_coe L (L^2)⁻¹ T V hT y hSupp
  rw [← Complex.ofReal_inv]
  simpa only [inv_pow] using hh

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_actual_centered_laterAddition_morrey_norm
    {Ω : Type*} [MeasurableSpace Ω] {m B a D P Q q : ℝ} (hm : 0 < m) (ha : a < 2)
    (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (L η : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop)
    (hη : ∀ i, 0 < η i) (hLo : ∀ i, P*q^i ≤ η i) (hHi : ∀ i, η i ≤ Q*q^i)
    (W : ℕ → ℕ → UnitTorusOperator) (y : ℕ → EuclideanRealL2) {N : ℕ}
    (ρ : ℕ → ℕ → ℝ) (hρ : ∀ i n, 0 < ρ i n) (hρLim : ∀ i, Tendsto (ρ i) atTop (𝓝 (η i)))
    (d : ℕ → ℕ → ℕ) (U : ℕ → ℕ → ScreeningPotentialSection Ω)
    (Qstep : ∀ i n, Fin (d i n+1) → ScreeningRadius)
    (sample : ∀ i n, Ω × (Fin (d i n+1) → UnitTorusCandidate))
    (hRadius : ∀ i n, (Qstep i n (Fin.last (d i n))).radius = (L n)⁻¹*ρ i n)
    (hWidth : ∀ i n, (Qstep i n (Fin.last (d i n))).width = B*(Qstep i n (Fin.last (d i n))).radius)
    (hSupp : ∀ n, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 (L n) → y n x = 0)
    (hTight : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop, (∫ x in (closedBall 0 M)ᶜ, (y n x)^2) ≤ ε^2)
    (hMor : ∀ i, ∀ᶠ n in atTop, ∀ x : Coordinates 4,
      (∫ z in closedBall x (η i), (y n z)^2) ≤ (D*(η i)^a)^2) :
    let V (i n : ℕ) (x : UnitTorus) := physicalScreeningLastJump m hm (U i n) (Qstep i n) (sample i n) x
    let A (i j n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
      ((((L n)^2 : ℝ)⁻¹ : ℂ) • @rareTransportOperator (L n) (hL₀ n) (W j n-W i n))
    (∀ i, ∀ᶠ n in atTop, W (i+1) n-W i n =
      (physicalScreeningLastJumpSection m hm (U i n) (Qstep i n)).operator (sample i n)) →
    (∀ i M, 0 ≤ M → ∀ᶠ n in atTop, ∃ S : Finset UnitTorus, S.card ≤ N ∧
      ∀ x ∈ closedBall (0:UnitTorus) ((L n)⁻¹*M), V i n x ≠ 0 →
        ∃ z ∈ S, x ∈ closedBall z ((Qstep i n (Fin.last (d i n))).radius/2)) →
    ∃ C ≥ 0, ∀ j, ∀ᶠ n in atTop, ‖A 0 j n (y n)‖ ≤ C*(η j)^(a-2) := by
  intro V A hStep hCover
  let r (n : ℕ) := (L n)⁻¹
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (hL₀ n).out
  have hrLim : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  let v (i n : ℕ) := A i (i+1) n (y n)
  have hProd (i : ℕ) : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      v i n x = (r n)^2*V i n (torusProjection4 1 (r n • x))*y n x := by
    filter_upwards [hStep i] with n hn
    letI : Fact (0 < L n) := hL₀ n
    change ⇑(rareCenteredRealize ((((L n)^2 : ℝ)⁻¹ : ℂ) • rareTransportOperator (L n) (W (i+1) n-W i n))
      (y n)) =ᵐ[volume] _
    rw [hn]
    exact rareCentered_actualLastJump_coe (L n) hm (U i n) (Qstep i n) (sample i n) (y n) (hSupp n)
  have hPiece (i : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ‖v i n‖ ≤ (8*Real.sqrt N*D)*(η i)^(a-2)+ε :=
    eventually_rareLaterAddition_physical_morrey_norm_le hm (hη i) hD r (ρ i) hr (hρ i) hrLim (hρLim i)
      (d i) (U i) (Qstep i) (sample i) (hRadius i) (hWidth i) y (v i)
      (hProd i) hTight (hCover i) (hMor i) ε hε
  exact exists_eventually_rareCenteredLaterAddition_morrey_norm L hL₀ η hη W y hP hQ hq hq₁ ha
    (by positivity : 0 ≤ 8*Real.sqrt N*D) hLo hHi hPiece

end FixedMass
