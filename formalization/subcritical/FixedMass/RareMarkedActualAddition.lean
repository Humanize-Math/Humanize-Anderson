import FixedMass.RareMarkedCenteredCutoffLimit
import FixedMass.RareMarkedRealPairing
import FixedMass.RareMarkedAddedProduct

/-! Individual marked additions in the physical rare weak equation. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 250000
set_option maxRecDepth 3000

def centeredMarkedResponse (d : RareRayleighScales) {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (U : ℕ → ℕ → UnitTorusOperator) (p : ℕ × ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  @rareCenteredRealize (d.L p.2) (d.hL₀ p.2)
    (@rareTransportOperator (d.L p.2) (d.hL₀ p.2) (d.markedResponse hm hα.le U p.1 p.2))

def centeredMarkedGram (d : RareRayleighScales) {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (U : ℕ → ℕ → UnitTorusOperator) (p : ℕ × ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  let K := cutoffGreen m (d.τ p.1 p.2) hm (d.hτ₀ p.1 p.2)
  let S := terminalSmoothing α (d.τ p.1 p.2) hα.le (d.hτ₀ p.1 p.2)
  let J := S*effectiveMarked K (U p.1 p.2)*S
  @rareCenteredRealize (d.L p.2) (d.hL₀ p.2) (@rareTransportOperator (d.L p.2) (d.hL₀ p.2) J)

theorem centeredMarkedResponse_eventually_norm_le (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re) :
    ∀ᶠ p in rareIteratedLimit,
      ‖d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (sample j n)) p‖ ≤ (m+1+α⁻¹)/δ := by
  have h := d.markedResponse_eventually_norm_le hm hα hδ (fun j n => (U j n).operator (sample j n))
    (fun j n => (U j n).operator_inner_symmetric (sample j n)) hGap
  refine h.mono fun p hp => ?_
  letI : Fact (0 < d.L p.2) := d.hL₀ p.2
  refine (rareCenteredRealize_norm_le _).trans ?_
  rw [rareTransportOperator_norm]
  exact hp

theorem centeredMarkedGram_inner (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    (p : ℕ × ℕ) (x y : EuclideanRealL2) :
    let T (j n : ℕ) := (U j n).operator (sample j n)
    let W := d.centeredMarkedResponse hm hα T
    let J := d.centeredMarkedGram hm hα T
    ⟪W p x,W p y⟫_ℝ = ⟪x,J p y⟫_ℝ := by
  intro T W J
  have hInv : IsUnit (1 - (U p.1 p.2).operator (sample p.1 p.2) *
      cutoffGreen m (d.τ p.1 p.2) hm (d.hτ₀ p.1 p.2)) :=
    screenedFactor_isUnit_of_positive_gap hm (d.hτ₀ p.1 p.2)
    (div_pos hδ (d.hτ₀ p.1 p.2)) ((U p.1 p.2).operator (sample p.1 p.2))
    ((U p.1 p.2).operator_inner_symmetric (sample p.1 p.2)) (hGap p.1 p.2)
  have h := @rare_marked_centered_inner Ω _ (d.L p.2) (d.hL₀ p.2) m α (d.τ p.1 p.2)
    hm hα (d.hτ₀ p.1 p.2) (U p.1 p.2) (sample p.1 p.2) hInv x y
  dsimp only [W, J, centeredMarkedResponse, centeredMarkedGram, markedResponse, T]
  dsimp only at h
  with_reducible exact h

theorem tendsto_physical_centered_marked_localEnergy (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    (μ : ℝ)
    (hWeak : ∀ x y : EuclideanRealL2,
      Tendsto (fun p => ⟪x,d.centeredMarkedGram hm hα (fun j n => (U j n).operator (sample j n)) p y⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪x,y⟫_ℝ)))
    {χ : Coordinates 4 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1) (u : EuclideanRealL2) :
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (sample j n))
    Tendsto (fun p => ∫ x, χ x*(W p u x)^2) rareIteratedLimit (𝓝 (μ*(∫ x, χ x*(u x)^2))) := by
  intro W
  let T (j n : ℕ) := (U j n).operator (sample j n)
  let J := d.centeredMarkedGram hm hα T
  let C := (m+1+α⁻¹)/δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : ∀ᶠ p in rareIteratedLimit, ‖W p‖ ≤ C :=
    d.centeredMarkedResponse_eventually_norm_le hm hδ hα U sample hGap
  have hJ (p : ℕ × ℕ) (x y : EuclideanRealL2) : ⟪W p x,W p y⟫_ℝ = ⟪x,J p y⟫_ℝ :=
    d.centeredMarkedGram_inner hm hδ hα U sample hGap p x y
  have hComm (f : EuclideanRealL2) :
      let M := rareEuclideanCutoffMultiplication χ hχ.measurable h₀ h₁
      Tendsto (fun p => M (W p f)-W p (M f)) rareIteratedLimit (𝓝 0) :=
    d.tendsto_rareCentered_marked_cutoff_commutator hm hδ hα U sample hGap hχ hχc h₀ h₁ f
  exact tendsto_rareMarkedLocalEnergy W J hC hW hJ hWeak χ hχ.measurable h₀ h₁ hComm u

theorem tendsto_physical_centered_marked_addedPotential (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    (centers : ℕ → NonemptyCompacts (Coordinates 4)) (limitCenters : NonemptyCompacts (Coordinates 4))
    (hCenters : Tendsto (fun n => hausdorffDist (centers n : Set (Coordinates 4)) limitCenters) atTop (𝓝 0))
    (η : ℕ → ℝ) {η₀ B : ℝ} (hη₀ : 0 < η₀) (hB : 0 < B) (hη : Tendsto η atTop (𝓝 η₀))
    (μ : ℝ)
    (hWeak : ∀ x y : EuclideanRealL2,
      Tendsto (fun p => ⟪x,d.centeredMarkedGram hm hα (fun j n => (U j n).operator (sample j n)) p y⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪x,y⟫_ℝ)))
    (u v : EuclideanRealL2) :
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (sample j n))
    Tendsto (fun p => ∫ x, rareAddedPotential (centers p.2 : Set (Coordinates 4)) (η p.2) B x*(W p u x*W p v x))
      rareIteratedLimit (𝓝 (μ*(∫ x, rareAddedPotential (limitCenters : Set (Coordinates 4)) η₀ B x*(u x*v x)))) := by
  intro W
  apply tendsto_rareMarkedAddedPotential_mul centers limitCenters hCenters η hη₀ hB hη W u v μ
  intro f χ C hLipschitz hCompact h₀ h₁
  exact d.tendsto_physical_centered_marked_localEnergy hm hδ hα U sample hGap μ hWeak
    hLipschitz.continuous hCompact h₀ h₁ f

/-- Local center extraction allows either an eventually empty sequence
or a compact Hausdorff limit along the selected samples. -/
theorem tendsto_physical_centered_marked_addedPotential_selected (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    (A : ℕ → Set (Coordinates 4)) (A₀ : Set (Coordinates 4))
    (hA : ((∀ᶠ n in atTop, A n = ∅) ∧ A₀ = ∅) ∨
      ∃ (C : ℕ → NonemptyCompacts (Coordinates 4)) (C₀ : NonemptyCompacts (Coordinates 4)),
        (∀ᶠ n in atTop, (C n : Set (Coordinates 4)) = A n) ∧ (C₀ : Set (Coordinates 4)) = A₀ ∧
        Tendsto (fun n => hausdorffDist (C n : Set (Coordinates 4)) C₀) atTop (𝓝 0))
    (η : ℕ → ℝ) {η₀ B : ℝ} (hη₀ : 0 < η₀) (hB : 0 < B) (hη : Tendsto η atTop (𝓝 η₀)) (μ : ℝ)
    (hWeak : ∀ x y : EuclideanRealL2,
      Tendsto (fun p => ⟪x,d.centeredMarkedGram hm hα (fun j n => (U j n).operator (sample j n)) p y⟫_ℝ)
        rareIteratedLimit (𝓝 (μ*⟪x,y⟫_ℝ)))
    (u v : EuclideanRealL2) :
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (sample j n))
    Tendsto (fun p => ∫ x,rareAddedPotential (A p.2) (η p.2) B x*(W p u x*W p v x))
      rareIteratedLimit (𝓝 (μ*(∫ x,rareAddedPotential A₀ η₀ B x*(u x*v x)))) := by
  intro W
  rcases hA with ⟨hA,hA₀⟩ | ⟨C,C₀,hC,hC₀,hDist⟩
  · rw [hA₀,rareAddedPotential_empty]
    simpa only [Pi.zero_apply,zero_mul,integral_zero,mul_zero] using
      tendsto_rareAddedPotential_empty_selected A hA η B (fun p x => W p u x*W p v x)
  · rw [← hC₀]
    have h := d.tendsto_physical_centered_marked_addedPotential hm hδ hα U sample hGap C C₀ hDist
      η hη₀ hB hη μ hWeak u v
    change Tendsto (fun p => ∫ x,rareAddedPotential (C p.2 : Set (Coordinates 4)) (η p.2) B x*
      (W p u x*W p v x)) rareIteratedLimit _ at h
    refine h.congr' ?_
    apply Filter.eventually_curry_iff.2
    exact .of_forall fun j => hC.mono fun n hn => by
      change (∫ x,rareAddedPotential (C n : Set (Coordinates 4)) (η n) B x*(W (j,n) u x*W (j,n) v x)) =
        ∫ x,rareAddedPotential (A n) (η n) B x*(W (j,n) u x*W (j,n) v x)
      rw [hn]

end RareRayleighScales
end FixedMass
