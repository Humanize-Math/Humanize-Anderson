import FixedMass.PhysicalLocalizedActivationScore
import FixedMass.PhysicalCandidateOnlyMecke
import FixedMass.PhysicalTruncation

/-! Identification of a fixed physical history with the real boundary of
the local analytic phase on the event where the field was not clipped. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalFrozenCandidateGaussianPhase_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalCandidateOnlyIncrement_operator_eq_of_forced
    (m : ℝ) (hm : 0 < m) (s : ScreeningLocationStage)
    (U : ScreeningPotentialSection ℝ) (b : Fin s.count → Bool) (t u : ℝ) :
    (physicalCandidateOnlyIncrement m hm s.radius U).operator (t,s.marked (s.forcedMarks b)) =
      (physicalCandidateOnlyIncrement m hm s.radius U).operator (u,s.marked (s.forcedMarks b)) := by
  classical
  let w := s.marked (s.forcedMarks b)
  let A := physicalCandidateOnlyIncrement m hm s.radius U
  have hReg (v : ℝ) (x : UnitTorus) :
      x ∈ physicalActiveCandidateRegion m hm s.radius U (v,w) ↔
        ∃ i : Fin s.count, b i = true ∧ dist x (s.centre i) ≤ 2*s.radius.width := by
    change (∃ i : Fin s.count, s.forcedMarks b i ≤
      activationProbability s.radius.delta (screeningEnergy m hm s.radius U v (s.centre i)) ∧
      dist x (s.centre i) ≤ 2*s.radius.width) ↔ _
    simp only [s.forcedMarks_active_iff]
  have hV (x : UnitTorus) : A.value ((t,w),x) = A.value ((u,w),x) := by
    have h := (hReg t x).trans (hReg u x).symm
    dsimp only [A,physicalCandidateOnlyIncrement]
    exact if_congr h rfl rfl
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [A.operator_coe (t,w) f,A.operator_coe (u,w) f] with x hx hy
  rw [hx,hy,hV]

private theorem rawPotential_add_realProfile
    (strength ε : ℝ) (noise profile : C(UnitTorus, ℂ))
    (hReal : ∀ x : UnitTorus, ((profile x).re : ℂ) = profile x) (t : ℝ) :
    rawPotential strength ε (noise+(t : ℂ) • profile) =
      rawPotential strength ε noise + (coupling strength ε : ℂ) • ((t : ℂ) • profile) := by
  ext x
  change ((coupling strength ε * ((noise+(t : ℂ) • profile : C(UnitTorus,ℂ)) x).re : ℝ) : ℂ) = _
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,Complex.add_re,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change ((coupling strength ε*((noise x).re+t*(profile x).re) : ℝ) : ℂ) =
    ((coupling strength ε*(noise x).re : ℝ) : ℂ)+(coupling strength ε : ℂ)*((t : ℂ)*profile x)
  rw [← hReal x]
  simp only [Complex.ofReal_re]
  push_cast
  ring

theorem physicalCandidateOnly_operator_eq_of_no_clip
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (φ : UnitTorusMollifier) (hε : 0 < ε) (r : ℝ) (S : Set UnitTorus) (hS : MeasurableSet S)
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (history : ScreeningLocationHistory ss)
    (stage : ScreeningLocationStage) (b : Fin stage.count → Bool) (t : ℝ) :
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let U := physicalScreeningPath m hm
      (localizedGaussianScreeningInitial hB strength ε counterterm noise d)
      (screeningLocationHistorySteps ss history)
    let w := stage.marked (stage.forcedMarks b)
    let J₀ := (physicalCandidateOnlyIncrement m hm stage.radius U).operator (0,w)
    let V := -(torusMultiplication (rawPotential strength ε noise - ContinuousMap.const UnitTorus (counterterm : ℂ)) +
      screeningLocationHistoryCorrection m hm ss history - J₀)
    (∀ x, |g*((noise+(t : ℂ) • d : C(UnitTorus, ℂ)) x).re| ≤ B/ε^2) →
    -((physicalCandidateOnlyScreening m hm stage.radius U).operator (t,w)) =
      V-torusScaledNoiseOperator (g : ℂ) ((t : ℂ) • d) := by
  intro g d U w J₀ V hNoClip
  let U₀ := localizedGaussianScreeningInitial hB strength ε counterterm noise d
  let C := screeningLocationHistoryCorrection m hm ss history
  let R := torusMultiplication (rawPotential strength ε noise - ContinuousMap.const UnitTorus (counterterm : ℂ))
  let A := torusScaledNoiseOperator (g : ℂ) ((t : ℂ) • d)
  have hClip := (clampedPotential_eq_iff hB (noise+(t : ℂ) • d)).2 hNoClip
  have hReal (x : UnitTorus) : ((d x).re : ℂ) = d x := by
    change ((Complex.ofReal ⟪localCubeGaussianDirection r S hS,φ.test hε x⟫_ℝ).re : ℂ) = _
    rfl
  have hSeed : U₀.operator t = R+A := by
    dsimp only [U₀]
    unfold localizedGaussianScreeningInitial
    rw [clampedScreeningInitial_operator_eq,initialEffectivePotential,hClip,rawPotential_add_realProfile strength ε noise d hReal t]
    change torusMultiplication (rawPotential strength ε noise + (g : ℂ) • ((t : ℂ) • d) -
        ContinuousMap.const UnitTorus (counterterm : ℂ)) = R+A
    simp only [R,A,torusScaledNoiseOperator,← torusMultiplicationCLM_apply,map_add,map_sub,map_smul]
    abel
  have hPref : U.operator t = U₀.operator t+C :=
    screeningLocationHistorySteps_operator_eq_add m hm ss history U₀ t
  rw [physicalCandidateOnlyScreening_operator,hPref,hSeed,
    show (physicalCandidateOnlyIncrement m hm stage.radius U).operator (t,w) = J₀ from
      physicalCandidateOnlyIncrement_operator_eq_of_forced m hm stage U b t 0]
  dsimp only [V,R,A,C,J₀]
  abel

theorem physicalCandidateOnlyGaussianRealPotential_eq_of_no_clip
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (φ : UnitTorusMollifier) (hε : 0 < ε) (r : ℝ) (S : Set UnitTorus) (hS : MeasurableSet S)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (history : ScreeningLocationHistory ss)
    (stage : ScreeningLocationStage) (b : Fin stage.count → Bool) (t : ℝ) :
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let U := physicalScreeningPath m hm
      (localizedGaussianScreeningInitial hB strength ε counterterm noise d)
      (screeningLocationHistorySteps ss history)
    let w := stage.marked (stage.forcedMarks b)
    let J₀ := (physicalCandidateOnlyIncrement m hm stage.radius U).operator (0,w)
    let V := -(torusMultiplication (rawPotential strength ε noise - ContinuousMap.const UnitTorus (counterterm : ℂ)) +
      screeningLocationHistoryCorrection m hm ss history - J₀)
    (∀ x, |g*((noise+(t : ℂ) • d : C(UnitTorus, ℂ)) x).re| ≤ B/ε^2) →
    localGaussianRealPotential V (dampingSquareRoot (unitTorusMollifiedIndicator κ S hS)) (g/r^2) t =
      -((physicalCandidateOnlyScreening m hm stage.radius U).operator (t,w)) := by
  intro g d U w J₀ V hNoClip
  have hOp : -((physicalCandidateOnlyScreening m hm stage.radius U).operator (t,w)) =
      V-torusScaledNoiseOperator (g : ℂ) ((t : ℂ) • d) :=
    physicalCandidateOnly_operator_eq_of_no_clip hB strength ε counterterm noise φ hε r S hS
      m hm ss history stage b t hNoClip
  rw [hOp]
  have hZ := localGaussianPotential_eq_mollifiedCubeShift φ hε (r := r) S hS κ hκ hκ₀ hMass V 0 g (t : ℂ)
  simpa only [localGaussianPotential_eq_damped,Complex.ofReal_re,Complex.ofReal_im,zero_mul,localDamping,
    Complex.ofReal_zero,zero_smul,add_zero,smul_zero,sub_zero,d] using hZ

theorem physicalCandidateOnlyGaussianPhase_boundary_of_no_clip {J : Type*}
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (φ : UnitTorusMollifier) (hε : 0 < ε) (r : ℝ) (S : Set UnitTorus) (hS : MeasurableSet S)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (history : ScreeningLocationHistory ss)
    (stage : ScreeningLocationStage) (b : Fin stage.count → Bool) (σ : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (t : ℝ) :
    let g := coupling strength ε
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    let U := physicalScreeningPath m hm
      (localizedGaussianScreeningInitial hB strength ε counterterm noise d)
      (screeningLocationHistorySteps ss history)
    let w := stage.marked (stage.forcedMarks b)
    let J₀ := (physicalCandidateOnlyIncrement m hm stage.radius U).operator (0,w)
    let V := -(torusMultiplication (rawPotential strength ε noise - ContinuousMap.const UnitTorus (counterterm : ℂ)) +
      screeningLocationHistoryCorrection m hm ss history - J₀)
    (∀ x, |g*((noise+(t : ℂ) • d : C(UnitTorus, ℂ)) x).re| ≤ B/ε^2) →
    physicalCandidateOnlyPhase m hm stage.radius U σ g s f (t,w) =
      localGaussianPhase m hm V (dampingSquareRoot (unitTorusMollifiedIndicator κ S hS)) σ
        (g/r^2) g s f (t : ℂ) := by
  intro g d U w J₀ V hNoClip
  have hZ := localGaussianPotential_eq_mollifiedCubeShift φ hε (r := r) S hS κ hκ hκ₀ hMass V σ g (t : ℂ)
  have hOp : -((physicalCandidateOnlyScreening m hm stage.radius U).operator (t,w)) =
      V-torusScaledNoiseOperator (g : ℂ) ((t : ℂ) • d) :=
    physicalCandidateOnly_operator_eq_of_no_clip hB strength ε counterterm noise φ hε r S hS
      m hm ss history stage b t hNoClip
  unfold physicalCandidateOnlyPhase physicalScreeningPhaseReadout localGaussianPhase terminalShiftedInverse
  rw [hOp,hZ]
  simp only [localDamping,Complex.ofReal_zero,zero_smul,add_zero,d]

end FixedMass
