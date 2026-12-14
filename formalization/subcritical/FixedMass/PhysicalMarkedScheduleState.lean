import FixedMass.PhysicalMarkedPointPathState
import FixedMass.PhysicalMarkedJumpSourceCell

/-! Exact identification of the initial, prefix, and last-jump marked
observables on the common physical schedule law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNormalizedMarkedScheduleState {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {m r₀ θ : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ) (U : ScreeningPotentialSection Ω)
    (q : Fin n → ScreeningRadius) (r : ℝ) (x y : UnitTorus) (i : Fin (n+1)) :
    ℝ → Ω × (Fin n → UnitTorusCandidate) → ℝ :=
  physicalNormalizedMarkedPointState hm hr₀ hθ
    (physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt_succ i.isLt)) r x y

theorem physicalNormalizedMarkedScheduleState_comp_prefix {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {m r₀ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (r : ℝ) (x y : UnitTorus)
    (i : Fin (n+1)) (v : ℝ) :
    let h := Nat.le_of_lt_succ i.isLt
    let U' := physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)
    physicalNormalizedMarkedScheduleState hm hr₀ hθ U q r x y i v =
      physicalNormalizedMarkedPointState hm hr₀ hθ U' r x y v ∘ screeningPrefixView h := by
  intro h U'
  funext ω
  unfold physicalNormalizedMarkedScheduleState physicalNormalizedMarkedPointState
  rw [physicalScreeningOnSchedulePrefix_operator]
  rfl

theorem physicalNormalizedMarkedScheduleState_initial {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {m r₀ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (r : ℝ) (x y : UnitTorus) :
    physicalNormalizedMarkedScheduleState hm hr₀ hθ U q r x y 0 0 =
      (fun ω => r^4*(physicalHeatSmoothedKernel hθ
        (effectiveMarked (cutoffGreen m (r₀^2) hm (pow_pos hr₀ 2)) (U.operator ω)) (x,y)).re) ∘ Prod.fst := by
  funext p
  unfold physicalNormalizedMarkedScheduleState physicalNormalizedMarkedPointState
  rw [physicalScreeningOnSchedulePrefix_operator]
  rw [show physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt_succ (0:Fin (n+1)).isLt) p = U.operator p.1 from
    physicalScreeningPrefixOperator_zero m hm U q p]
  rw [cutoffGreenLog,show cutoffTime r₀ 0 = r₀^2 by simp [cutoffTime],cutoffGreenPath_of_pos hm (sq_pos_of_pos hr₀)]
  rfl

theorem physicalNormalizedMarkedScheduleState_terminal {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {m r₀ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (r : ℝ) (x y : UnitTorus) (T : ℝ) :
    physicalNormalizedMarkedScheduleState hm hr₀ hθ U q r x y (Fin.last n) T =
      physicalNormalizedMarkedPointState hm hr₀ hθ (physicalScreeningOnProduct m hm U q) r x y T := by
  funext ω
  unfold physicalNormalizedMarkedScheduleState physicalNormalizedMarkedPointState
  rw [physicalScreeningOnSchedulePrefix_operator]
  rw [show physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt_succ (Fin.last n).isLt) ω =
    (physicalScreeningOnProduct m hm U q).operator ω from physicalScreeningPrefixOperator_all m hm U q ω]

set_option maxHeartbeats 1300000 in
theorem physicalNormalizedMarkedScheduleState_jump {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {m r₀ θ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (r : ℝ) (x y : UnitTorus)
    (i : Fin n) (v : ℝ) (hρ : (q i).radius = r₀*Real.exp v) :
    let U₀ := physicalScreeningPrefixSection m hm U (physicalStagePrefix q i)
    let U₁ := physicalScreeningOnProduct m hm U (physicalStagePrefix q i)
    (fun p => physicalNormalizedMarkedScheduleState hm hr₀ hθ U q r x y i.succ v p-
      physicalNormalizedMarkedScheduleState hm hr₀ hθ U q r x y i.castSucc v p) =
      (fun ω => r^4*(physicalMarkedLastJumpKernel hm (q i).radius_pos hθ U₀ U₁ ((x,y),ω)).re) ∘ screeningPrefixView i.isLt := by
  intro U₀ U₁
  funext p
  unfold physicalNormalizedMarkedScheduleState physicalNormalizedMarkedPointState
  simp only [physicalScreeningOnSchedulePrefix_operator]
  rw [physicalScreeningPrefixOperator_post,physicalScreeningPrefixOperator_pre]
  have hK : cutoffGreenLog m hm r₀ v = cutoffGreen m ((q i).radius^2) hm (pow_pos (q i).radius_pos 2) := by
    unfold cutoffGreenLog
    rw [cutoffTime_eq_logRadius_sq,← hρ,cutoffGreenPath_of_pos hm (pow_pos (q i).radius_pos 2)]
  rw [hK]
  simp only [Function.comp_apply,physicalMarkedLastJumpKernel,Complex.sub_re,mul_sub]
  rfl

end FixedMass
