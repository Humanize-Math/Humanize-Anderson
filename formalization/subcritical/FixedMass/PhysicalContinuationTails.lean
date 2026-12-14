import FixedMass.PhysicalCountertermMeanPieces
import FixedMass.PhysicalRoughEvent
import FixedMass.PhysicalNonlinearFrozenMoments

/-! The ordinary and inserted rough probabilities on the actual finite
candidate products, and the equality at their common endpoint. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def physicalOrdinaryRoughTail (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) {j : ℕ} (q : Fin j → ScreeningRadius)
    (u z : ℝ) : ℝ :=
  let r := r₀*Real.exp u
  let hr := mul_pos hr₀ (Real.exp_pos u)
  let μ := physicalScreeningProductLaw P L q
  let V := ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator u
  μ.real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hr)) r z V (0:UnitTorus))ᶜ

def physicalInsertedRoughTail (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {α : ℝ} (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) {j : ℕ} (q : Fin (j+1) → ScreeningRadius)
    (u z : ℝ) : ℝ :=
  let pre := (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex
    (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)
  let post := physicalScreeningOnProduct m hm U q
  let b := q (Fin.last j)
  let r := b.radius
  let hr := b.radius_pos
  let μ := physicalScreeningProductLaw P L q
  let V (ω : Ω × (Fin (j+1) → UnitTorusCandidate)) :=
    effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2))
      ((pre.subtractScaled (pre.subtractScaled post 1) u).operator ω)
  μ.real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hr)) r z V (0:UnitTorus))ᶜ

def physicalContinuationActivationProbability (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) {j : ℕ} (q : Fin (j+1) → ScreeningRadius) : ℝ :=
  let b := q (Fin.last j)
  let q₀ := q ∘ Fin.castSucc
  let μ := physicalScreeningProductLaw P L q₀
  μ.real {ω | screeningEnergy m hm b (physicalScreeningOnProduct m hm U q₀) ω (0:UnitTorus) < 5*b.delta}

set_option maxHeartbeats 1300000 in
theorem physicalOrdinaryRoughTail_eq_at_cutoff (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) {j : ℕ} (q : Fin j → ScreeningRadius) (u z : ℝ) :
    let r := r₀*Real.exp u
    let hr := mul_pos hr₀ (Real.exp_pos u)
    let μ := physicalScreeningProductLaw P L q
    let V (ω : Ω × (Fin j → UnitTorusCandidate)) := effectivePotential
      (cutoffGreen m (r^2) hm (pow_pos hr 2)) ((physicalScreeningOnProduct m hm U q).operator ω)
    physicalOrdinaryRoughTail P L m hm hr₀ hα U q u z =
      μ.real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hr)) r z V (0:UnitTorus))ᶜ := by
  intro r hr μ V
  unfold physicalOrdinaryRoughTail
  have h : ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator u = V :=
    ordinaryEffectivePath_eq_at_logRadius hm hr₀ _ _
  rw [h]

theorem physicalRoughKernelGood_effective_eq_of_radius_eq
    {m α r R : ℝ} (hm : 0 < m) (hα : 0 < α) (hr : 0 < r) (hR : 0 < R)
    (h : r = R) (U : ScreeningPotentialSection Ω) (z : ℝ) :
    physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hr)) r z
      (fun ω ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)) 0 =
    physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hR)) R z
      (fun ω ↦ effectivePotential (cutoffGreen m (R^2) hm (pow_pos hR 2)) (U.operator ω)) 0 := by
  subst R
  rfl

set_option maxHeartbeats 1400000 in
theorem physicalOrdinaryRoughTail_eq_insertedRoughTail_one (P : Measure Ω) (L m : ℝ) (hm : 0 < m)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) {j : ℕ} (q : Fin (j+1) → ScreeningRadius)
    (u z : ℝ) (hu : cutoffTime r₀ u = (q (Fin.last j)).radius^2) :
    physicalOrdinaryRoughTail P L m hm hr₀ hα U q u z =
      physicalInsertedRoughTail P L m hm hα U q 1 z := by
  let r := r₀*Real.exp u
  let hr := mul_pos hr₀ (Real.exp_pos u)
  let μ := physicalScreeningProductLaw P L q
  let post := physicalScreeningOnProduct m hm U q
  let pre := (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex
    (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)
  let b := q (Fin.last j)
  have hr' : r = b.radius := by
    have h : r^2 = b.radius^2 := (cutoffTime_eq_logRadius_sq r₀ u).symm.trans hu
    exact le_antisymm ((sq_le_sq₀ hr.le b.radius_pos.le).mp h.le)
      ((sq_le_sq₀ b.radius_pos.le hr.le).mp h.ge)
  have hU (ω) : ((pre.subtractScaled (pre.subtractScaled post 1) 1).operator ω) = post.operator ω := by
    rw [ScreeningPotentialSection.subtractScaled_operator,ScreeningPotentialSection.subtractScaled_operator]
    simp
  rw [physicalOrdinaryRoughTail_eq_at_cutoff]
  change μ.real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hr)) r z
    (fun ω ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (post.operator ω)) 0)ᶜ =
      μ.real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos b.radius_pos)) b.radius z
      (fun ω ↦ effectivePotential (cutoffGreen m (b.radius^2) hm (pow_pos b.radius_pos 2))
        ((pre.subtractScaled (pre.subtractScaled post 1) 1).operator ω)) 0)ᶜ
  simp_rw [hU]
  rw [physicalRoughKernelGood_effective_eq_of_radius_eq hm hα hr b.radius_pos hr' post z]

end FixedMass
