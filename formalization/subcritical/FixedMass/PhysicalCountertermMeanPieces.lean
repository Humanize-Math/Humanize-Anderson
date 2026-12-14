import FixedMass.PhysicalMeanEndpoints
import FixedMass.PhysicalCandidateScheduleBound
import FixedMass.ShootingPath

/-! The physical §9.1 mean path with its inserted last-radius
interpolations. Even pieces are ordinary intervals and each odd piece
reads the next genuine marked update. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def physicalCountertermMeanPiece (P : Measure Ω) (L m : ℝ) (hm : 0 < m) (r₀ : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2) (i : ℕ) (C v : ℝ) : ℝ :=
  if hi : i/2 ≤ n then
    if i%2 = 0 then
      physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hi) f
        (C,s (i/2)+(s (i/2+1)-s (i/2))*v)
    else if hj : i/2 < n then
      physicalInsertedMeanPath P L m hm (physicalStagePrefix q ⟨i/2,hj⟩)
        (fun C ↦ clampedScreeningInitial hB strength ε C ξ hξ) f (C,v)
    else 0
  else 0

theorem physicalCountertermMeanPiece_even (P : Measure Ω) (L m : ℝ) (hm : 0 < m) (r₀ : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n j : ℕ} (hj : j ≤ n) (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2) (C v : ℝ) :
    physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j) C v =
      physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ (q ∘ Fin.castLE hj) f
        (C,s j+(s (j+1)-s j)*v) := by
  unfold physicalCountertermMeanPiece
  rw [show (2*j)/2 = j by omega]
  simp only [dif_pos hj,Nat.mul_mod_right,if_true]

theorem physicalCountertermMeanPiece_odd (P : Measure Ω) (L m : ℝ) (hm : 0 < m) (r₀ : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n j : ℕ} (hj : j < n) (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2) (C v : ℝ) :
    physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*j+1) C v =
      physicalInsertedMeanPath P L m hm (physicalStagePrefix q ⟨j,hj⟩)
        (fun C ↦ clampedScreeningInitial hB strength ε C ξ hξ) f (C,v) := by
  unfold physicalCountertermMeanPiece
  rw [show (2*j+1)/2 = j by omega]
  simp only [dif_pos hj.le,show (2*j+1)%2 ≠ 0 by omega,if_false,dif_pos hj]

private theorem physicalNormalizedMeanAtTime_eq_of_time_eq (P : Measure Ω) (m : ℝ) (hm : 0 < m)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : t = u) (V : ScreeningPotentialSection Ω) (f : UnitTorusL2) :
    physicalNormalizedMeanAtTime P m t hm ht V f = physicalNormalizedMeanAtTime P m u hm hu V f := by
  subst u
  rfl


set_option maxHeartbeats 1300000 in
theorem physicalCountertermMeanPiece_join (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2) (C : ℝ)
    (hCut : ∀ i : Fin n, cutoffTime r₀ (s (i.val+1)) = (q i).radius^2) :
    ∀ i, i+1 < 2*n+1 →
      physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f i C 1 =
        physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (i+1) C 0 := by
  intro i hi
  let j := i/2
  have hj : j < n := by dsimp only [j]; omega
  let k : Fin n := ⟨j,hj⟩
  let q' := physicalStagePrefix q k
  let U C := clampedScreeningInitial hB strength ε C ξ hξ
  have hQ : q' (Fin.last j) = q k := congrArg q (Fin.ext rfl)
  have hPre : q' ∘ Fin.castSucc = q ∘ Fin.castLE hj.le := by funext l; exact congrArg q (Fin.ext rfl)
  have hWhen : cutoffTime r₀ (s (j+1)) = (q' (Fin.last j)).radius^2 := by rw [hQ]; exact hCut k
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have hI : i = 2*j := by dsimp only [j]; omega
    rw [hI,physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ hj.le,
      physicalCountertermMeanPiece_odd P L m hm r₀ hB strength ε ξ hξ hj]
    have hTime : s j+(s (j+1)-s j)*1 = s (j+1) := by ring
    rw [hTime,physicalNormalizedMean_eq_meanAtTime P L m hm hr,
      physicalInsertedMeanPath_zero P L m hm, hPre]
    exact physicalNormalizedMeanAtTime_eq_of_time_eq _ m hm _ _ hWhen _ _
  · have hI : i = 2*j+1 := by dsimp only [j]; omega
    rw [hI,show 2*j+1+1 = 2*(j+1) by omega,
      physicalCountertermMeanPiece_odd P L m hm r₀ hB strength ε ξ hξ hj,
      physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ (Nat.succ_le_of_lt hj)]
    simp only [mul_zero,add_zero]
    rw [physicalNormalizedMean_eq_meanAtTime P L m hm hr,physicalInsertedMeanPath_one P L m hm]
    exact physicalNormalizedMeanAtTime_eq_of_time_eq _ m hm _ _ hWhen.symm _ _

theorem physicalCountertermMeanPiece_final (P : Measure Ω) (L m : ℝ) (hm : 0 < m) (r₀ : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2) (C : ℝ) :
    physicalCountertermMeanPiece P L m hm r₀ hB strength ε ξ hξ q s f (2*n) C 1 =
      physicalNormalizedMean P L m hm r₀ hB strength ε ξ hξ q f (C,s (n+1)) := by
  rw [physicalCountertermMeanPiece_even P L m hm r₀ hB strength ε ξ hξ le_rfl]
  have hCast : (Fin.castLE (le_refl n) : Fin n → Fin n) = id := funext (fun _ ↦ Fin.ext rfl)
  simp only [hCast,comp_id,mul_one,add_sub_cancel]

end FixedMass
