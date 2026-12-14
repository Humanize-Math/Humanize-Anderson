import FixedMass.PhysicalCoupledGaussianVariance
import FixedMass.PhysicalCoupledCutoffGeometry

/-! Uniform geometric constants for the actual Poisson insertion contour.
All regions are the manuscript's scaled torus balls or gauge cubes. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledStageGeometry_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open PhysicalCoupledLocationStage

structure PhysicalLocalInsertionGeometry {n : ℕ} (q : Fin (n+1) → ScreeningRadius)
    (φ : UnitTorusMollifier) (ε : ℝ) (z : UnitTorus) (K cut ball outer count entry : ℝ) where
  κ : C(UnitTorus, ℝ)
  κ_eq : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x
  κ_nonneg : ∀ x, 0 ≤ κ x
  κ_mass : (∫ x, κ x) = 1
  G : LocalTransferGeometry (q (Fin.last n)).radius K
  G_region : G.region = unitGaugeCube z (q (Fin.last n)).radius outer
  G_damping : G.d = unitTorusMollifiedIndicator κ
    (closedBall z (ball*(q (Fin.last n)).radius)) measurableSet_closedBall
  profile_off : ∀ x, (q (Fin.last n)).radius * Real.sqrt outer/2 < dist x z → G.d x = 0
  count_region : ∀ i, closedBall z ((q (Fin.last n)).radius * Real.sqrt outer/2+(q i).width/2) ⊆
    closedBall z (count*(q (Fin.last n)).radius)
  rare_reach : closedBall z ((q (Fin.last n)).width/2+
      screeningScheduleInputReach (q ∘ Fin.castSucc)+ε*φ.radius) ⊆
    closedBall z (entry*(q (Fin.last n)).radius)
  cutoff_at_inserted : ∀ x ∈ closedBall z (2*(q (Fin.last n)).width), G.χ x = 0 ∧ G.θ x = 0
  cutoff_at_prefix :
    let R := entry*(q (Fin.last n)).radius+ε*φ.radius
    let A := closedBall z (entry*(q (Fin.last n)).radius)
    ∀ (k₀ k₁ : Fin (n+1) → ℕ) (loc₀ : ∀ i, Fin (k₀ i) → UnitTorus) (loc₁ : ∀ i, Fin (k₁ i) → UnitTorus),
      let ss := physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R
      let s := physicalCountedCoupledLast k₀ k₁ q loc₀ loc₁ z A R
      ∀ x, (G.χ x ≠ 0 ∨ G.θ x ≠ 0) →
        max (exteriorRadius ss R) (exteriorRadius ss R+max 0 (s.radius.width/2)+2*s.radius.width) < dist x z
  ball_vol :
    0 < (volume : Measure UnitTorus).real (closedBall z (ball*(q (Fin.last n)).radius))
  variance :
    let r := (q (Fin.last n)).radius
    let A := closedBall z (entry*r)
    let T := closedBall z (ball*r)
    let c := pairedLocalCubeGaussianDirection r A T measurableSet_closedBall measurableSet_closedBall
    let v := ((‖c‖^2)⁻¹).toNNReal
    (2*(2*ball)^4)⁻¹ ≤ (v : ℝ) ∧ (v : ℝ) ≤ ((2*ball)^4)⁻¹

set_option maxHeartbeats 2700000 in
theorem UnitTorusMollifier.exists_physicalLocalInsertionGeometry
    (φ : UnitTorusMollifier) {b h d₀ : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hd₀ : 0 < d₀) :
    ∃ K cut ball outer count entry : ℝ,
      0 ≤ K ∧ 0 < cut ∧ 0 < ball ∧ 0 < outer ∧ 1 ≤ count ∧ 0 ≤ entry ∧
      ∀ {ε : ℝ} (hε : 0 < ε) {n : ℕ}
        (q : Fin (n+1) → ScreeningRadius) (z : UnitTorus),
      let r := (q (Fin.last n)).radius
      d₀*ε ≤ r → 2*(ball*r) ≤ 1 →
      (∀ i, (q i).width ≤ b*r) → (q (Fin.last n)).width = b*r →
      screeningScheduleInputReach (q ∘ Fin.castSucc) ≤ h*r →
      Nonempty (PhysicalLocalInsertionGeometry q φ ε z K cut ball outer count entry) := by
  let entry := b/2+h+φ.radius/d₀
  let Q := entry+φ.radius/d₀
  let D := 1+Q+(6/5)*h+(5/2)*b
  let cut := Real.pi^2*D^2
  let ball := physicalLocalGaussianCoreRadius cut d₀ φ.radius
  let outer := physicalLocalGaussianOuterGauge cut d₀ φ.radius
  let count := 1+Real.sqrt outer/2+b/2
  have hφ : 0 ≤ φ.radius := φ.radius_nonneg
  have hEntry : 0 ≤ entry := by unfold entry; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hDP : 0 < D := by unfold D; positivity
  have hCut : 0 < cut := by unfold cut; positivity
  have hBall : 0 < ball := by unfold ball physicalLocalGaussianCoreRadius; positivity
  have hOuter : 0 < outer := by
    change 0 < Real.pi^2*(ball+φ.radius/d₀)^2
    positivity
  have hCount : 1 ≤ count := by
    change 1 ≤ 1+Real.sqrt outer/2+b/2
    have hS := Real.sqrt_nonneg outer
    linarith
  obtain ⟨K,hK,hGeom⟩ := φ.exists_physicalLocalComparisonGeometry_uniform hCut hd₀
  refine ⟨K,cut,ball,outer,count,entry,hK,hCut,hBall,hOuter,hCount,hEntry,?_⟩
  intro ε hε n q z r hFine hSmall hWidths hWidth hReach
  have hr : 0 < r := (q (Fin.last n)).radius_pos
  let T := closedBall z (ball*r)
  let A := closedBall z (entry*r)
  let R := entry*r+ε*φ.radius
  have hNoise : ε*φ.radius ≤ (φ.radius/d₀)*r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd₀]
    nlinarith only [mul_le_mul_of_nonneg_right hFine φ.radius_nonneg]
  obtain ⟨κ,G,hκ,hκ₀,hMass,hRegion,hDamp,hZero⟩ := hGeom z hε hr hFine
  have hDamping : G.d = unitTorusMollifiedIndicator κ T measurableSet_closedBall := by
    change G.d = unitTorusMollifiedIndicator κ (closedBall z (ball*r)) _
    rw [mul_comm ball r]
    exact hDamp
  have hQBound : R ≤ Q*r := by
    change entry*r+ε*φ.radius ≤ (entry+φ.radius/d₀)*r
    exact (add_le_add_left hNoise (entry*r)).trans_eq (by ring)
  have hLarge₀ : Q+(6/5)*h+(5/2)*b ≤ D := by unfold D; linarith
  have hLarge₁ : 2*b ≤ D := by
    change 2*b ≤ 1+Q+(6/5)*h+(5/2)*b
    have hF : 2*b ≤ (5/2)*b := by linarith only [hb]
    exact hF.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨hAt,hCutoffs⟩ := physicalCountedCoupled_cutoffs_of_gauge q z A hDP.le hb hWidth hQBound hReach hLarge₀ hLarge₁ G hZero
  have hVar := pairedLocalBallGaussian_variance_bounds z hr hBall hSmall A measurableSet_closedBall
  refine ⟨⟨κ,hκ,hκ₀,hMass,G,hRegion,hDamping,?_,?_,?_,hAt,hCutoffs,hVar.1,hVar.2⟩⟩
  · exact physicalCoupled_profile_off_ball hr hOuter.le z G hRegion
  · intro i
    apply closedBall_subset_closedBall
    change r*Real.sqrt outer/2+(q i).width/2 ≤ (1+Real.sqrt outer/2+b/2)*r
    nlinarith only [hWidths i,hr.le]
  · apply closedBall_subset_closedBall
    change (q (Fin.last n)).width/2+screeningScheduleInputReach (q ∘ Fin.castSucc)+ε*φ.radius ≤
      (b/2+h+φ.radius/d₀)*r
    rw [hWidth]
    nlinarith only [hReach,hNoise]

end
end FixedMass
