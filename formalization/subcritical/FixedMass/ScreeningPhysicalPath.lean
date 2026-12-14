import FixedMass.Screening
import FixedMass.ScreeningTranslate
import FixedMass.PoissonCandidates
import FixedMass.ActivationFreshMarks
import FixedMass.ScreeningSchedule
import FixedMass.InitialGap

/-! The measurable physical screening path of v9, §2.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

/-- Candidate centres together with their activation marks. -/
abbrev UnitTorusCandidate := CandidateConfiguration (UnitTorus × ℝ)

/-- The pointwise effective potential in the sign convention
Q = D + L - U. Its ambient operator can therefore be used in the
physical Dirichlet Rayleigh infimum. -/
structure ScreeningPotentialSection (Ω : Type*) [MeasurableSpace Ω] where
  value : Ω × UnitTorus → ℝ
  measurable_value : Measurable value
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le_bound : ∀ z, |value z| ≤ bound

namespace ScreeningPotentialSection

variable {Ω : Type*} [MeasurableSpace Ω]

def operator (U : ScreeningPotentialSection Ω) (ω : Ω) : UnitTorusOperator := by
  let a : UnitTorus → ℂ := fun x => (U.value (ω,x) : ℂ)
  have ha : Measurable a :=
    Complex.continuous_ofReal.measurable.comp
      (U.measurable_value.comp ((measurable_const (a := ω)).prodMk measurable_id))
  have hB (x : UnitTorus) : ‖a x‖ ≤ U.bound := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs] using U.abs_le_bound (ω,x)
  exact boundedTorusMultiplication ha.aestronglyMeasurable (.of_forall hB)

theorem operator_measurable (U : ScreeningPotentialSection Ω) (f : UnitTorusL2) :
    Measurable (fun ω => U.operator ω f) :=
  measurable_boundedTorusMultiplication_apply (fun z => (U.value z : ℂ))
    (Complex.continuous_ofReal.measurable.comp U.measurable_value) (fun z => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using U.abs_le_bound z) f

theorem operator_inner_symmetric (U : ScreeningPotentialSection Ω) (ω : Ω) (f k : UnitTorusL2) :
    ⟪U.operator ω f,k⟫_ℂ = ⟪f,U.operator ω k⟫_ℂ :=
  boundedTorusMultiplication_inner_symmetric _ _ (.of_forall fun x => Complex.conj_ofReal (U.value (ω,x))) f k

theorem operator_norm_le (U : ScreeningPotentialSection Ω) (ω : Ω) :
    ‖U.operator ω‖ ≤ U.bound :=
  boundedTorusMultiplication_norm_le _ U.bound_nonneg _

theorem operator_coe (U : ScreeningPotentialSection Ω) (ω : Ω) (f : UnitTorusL2) :
    ⇑(U.operator ω f) =ᵐ[(volume : Measure UnitTorus)] fun x => (U.value (ω,x) : ℂ) * f x :=
  boundedTorusMultiplication_coe _ _ f

/-- Initial potential Y minus the counterterm, before any screening
modification. -/
def initial (Y : Ω × UnitTorus → ℝ) (hY : Measurable Y) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ z, |Y z| ≤ M) (C : ℝ) : ScreeningPotentialSection Ω where
  value z := Y z - C
  measurable_value := hY.sub measurable_const
  bound := M + |C|
  bound_nonneg := add_nonneg hM (abs_nonneg C)
  abs_le_bound z := (abs_sub (Y z) C).trans (add_le_add_right (hBound z) _)

end ScreeningPotentialSection

/-- At physical radius r, the tested cube has side width = B r. -/
structure ScreeningRadius where
  radius : ℝ
  radius_pos : 0 < radius
  width : ℝ
  delta : ℝ

private theorem unitTorus_closedBall_translate (x : UnitTorus) (b : ℝ) :
    (fun z : UnitTorus => z - x) ⁻¹' Metric.closedBall 0 b = Metric.closedBall x b := by
  ext z
  simp only [mem_preimage, Metric.mem_closedBall]
  have h : dist (z - x) (x - x) = dist z x := dist_sub_right z x x
  have h' : dist (z - x) 0 = dist z x := by simpa only [sub_self] using h
  rw [h']

/-- The pre-modification Rayleigh quotient on the physical translated
Dirichlet cube. -/
def screeningEnergy {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (ω : Ω) (x : UnitTorus) : ℝ :=
  unitTorusLocalEnergy m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) (U.operator ω)
    (Metric.closedBall x (q.width / 2))

theorem measurable_screeningEnergy {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) :
    Measurable (fun p : Ω × UnitTorus => screeningEnergy m hm q U p.1 p.2) := by
  have hEq : (fun p : Ω × UnitTorus => screeningEnergy m hm q U p.1 p.2) =
      fun p => unitTorusLocalEnergy m (q.radius ^ 2) hm (pow_pos q.radius_pos 2) (U.operator p.1)
        ((fun z => z - p.2) ⁻¹' Metric.closedBall 0 (q.width / 2)) := by
    funext p
    rw [unitTorus_closedBall_translate]
    rfl
  rw [hEq]
  exact measurable_movingUnitTorusLocalEnergy hm (pow_pos q.radius_pos 2)
    (fun p : Ω × UnitTorus => U.operator p.1) (Metric.closedBall 0 (q.width / 2))
    Prod.snd measurable_snd (fun f => (U.operator_measurable f).comp measurable_fst)

private def paddedCandidate {X : Type*} (x₀ : X) (w : CandidateConfiguration X) (i : ℕ) : X :=
  if h : i < w.1 then w.2 ⟨i,h⟩ else x₀

private theorem measurable_paddedCandidate {X : Type*} [MeasurableSpace X] (x₀ : X) (i : ℕ) :
    Measurable (fun w : CandidateConfiguration X => paddedCandidate x₀ w i) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun u : Fin n → X => paddedCandidate x₀ ⟨n,u⟩ i) ⁻¹' S)
  by_cases hn : i < n
  · have h : Measurable (fun u : Fin n → X => u ⟨i,hn⟩) := measurable_pi_apply _
    simpa [paddedCandidate, candidateMk, hn] using h hS
  · have h : Measurable (fun _ : Fin n → X => x₀) := measurable_const
    simpa [paddedCandidate, candidateMk, hn] using h hS

private theorem measurable_candidateSize {X : Type*} [MeasurableSpace X] :
    Measurable (fun w : CandidateConfiguration X => w.1) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun _ : Fin n → X => n) ⁻¹' S)
  exact measurable_const hS

/-- The screening increment from the actual finite marked configuration.
All activation tests use the same pre-modification potential. -/
def physicalScreeningIncrement {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (p : Ω × UnitTorus) : ℝ :=
  addScreeningPotential q.radius q.width q.delta
    (fun j => ((c p.1).2 j).1) (fun j => ((c p.1).2 j).2) (screeningEnergy m hm q U p.1) p.2

private theorem measurable_candidateScreeningPotential {Ω : Type*} [MeasurableSpace Ω]
    (r width δ : ℝ) (energy : Ω → UnitTorus → ℝ)
    (hEnergy : Measurable (fun p : Ω × UnitTorus => energy p.1 p.2))
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) :
    Measurable (fun p : Ω × UnitTorus => addScreeningPotential r width δ
      (fun j => ((c p.1).2 j).1) (fun j => ((c p.1).2 j).2) (energy p.1) p.2) := by
  let x₀ : UnitTorus × ℝ := (0,0)
  let H (p : Ω × UnitTorus) := addScreeningPotential r width δ
    (fun j => ((c p.1).2 j).1) (fun j => ((c p.1).2 j).2) (energy p.1) p.2
  change Measurable H
  let centres (n : ℕ) (ω : Ω) (j : Fin n) := (paddedCandidate x₀ (c ω) j).1
  let marks (n : ℕ) (ω : Ω) (j : Fin n) := (paddedCandidate x₀ (c ω) j).2
  let F (n : ℕ) (p : Ω × UnitTorus) :=
    addScreeningPotential r width δ (centres n p.1) (marks n p.1) (energy p.1) p.2
  have hF (n : ℕ) : Measurable (F n) := by
    have hC (j : Fin n) : Measurable (fun ω => centres n ω j) :=
      ((measurable_paddedCandidate x₀ j).comp hc).fst
    have hM (j : Fin n) : Measurable (fun ω => marks n ω j) :=
      ((measurable_paddedCandidate x₀ j).comp hc).snd
    have hE (j : Fin n) : Measurable (fun ω => energy ω (centres n ω j)) := by
      have hPair : Measurable (fun ω : Ω => (ω, centres n ω j)) := measurable_id.prodMk (hC j)
      exact hEnergy.comp hPair
    exact measurable_screeningPotential_uncurry r width δ (centres n) (marks n) energy hC hM hE
  have hEq (p : Ω × UnitTorus) : H p = F (c p.1).1 p := by
    have hP (j : Fin (c p.1).1) : paddedCandidate x₀ (c p.1) j = (c p.1).2 j := by
      simp [paddedCandidate, j.isLt]
    simp only [H, F, centres, marks, hP]
  have hSize : Measurable (fun p : Ω × UnitTorus => (c p.1).1) :=
    measurable_candidateSize.comp (hc.comp measurable_fst)
  intro S hS
  have hPreimage : H ⁻¹' S =
      ⋃ n : ℕ, {p : Ω × UnitTorus | (c p.1).1 = n} ∩ (F n ⁻¹' S) := by
    ext p
    rw [Set.mem_preimage, hEq, Set.mem_iUnion]
    constructor
    · exact fun h => ⟨(c p.1).1,rfl,h⟩
    · intro h
      obtain ⟨n,hn,hs⟩ := h
      change F n p ∈ S at hs
      rwa [show (c p.1).1 = n from hn]
  rw [hPreimage]
  exact MeasurableSet.iUnion fun n =>
    (hSize (measurableSet_singleton n)).inter (hF n hS)

theorem measurable_physicalScreeningIncrement {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) :
    Measurable (physicalScreeningIncrement m hm q U c) :=
  measurable_candidateScreeningPotential q.radius q.width q.delta (screeningEnergy m hm q U)
    (measurable_screeningEnergy m hm q U) c hc

/-- One update of the effective potential. The additive screening
potential raises the operator, so it is subtracted from U in Q = D + L - U. -/
def ScreeningPotentialSection.advance {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) : ScreeningPotentialSection Ω where
  value p := U.value p - physicalScreeningIncrement m hm q U c p
  measurable_value := U.measurable_value.sub (measurable_physicalScreeningIncrement m hm q U c hc)
  bound := U.bound + 2 * q.radius⁻¹ ^ 2
  bound_nonneg := add_nonneg U.bound_nonneg (by positivity)
  abs_le_bound p := by
    have hn := addScreeningPotential_nonneg q.radius q.width q.delta
      (fun j => ((c p.1).2 j).1) (fun j => ((c p.1).2 j).2) (screeningEnergy m hm q U p.1) p.2
    have h := addScreeningPotential_le q.radius q.width q.delta
      (fun j => ((c p.1).2 j).1) (fun j => ((c p.1).2 j).2) (screeningEnergy m hm q U p.1) p.2
    change |U.value p - physicalScreeningIncrement m hm q U c p| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ physicalScreeningIncrement m hm q U c p from hn)]
    exact add_le_add (U.abs_le_bound p) h

/-- A finite initial segment of the sequence of screening radii. -/
structure ScreeningStep (Ω : Type*) [MeasurableSpace Ω] where
  radius : ScreeningRadius
  candidates : Ω → UnitTorusCandidate
  measurable_candidates : Measurable candidates

def physicalScreeningPath {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m) :
    ScreeningPotentialSection Ω → List (ScreeningStep Ω) → ScreeningPotentialSection Ω
  | U, [] => U
  | U, s :: ss => physicalScreeningPath m hm
      (U.advance m hm s.radius s.candidates s.measurable_candidates) ss

theorem physicalScreeningPath_measurable {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (ss : List (ScreeningStep Ω)) (f : UnitTorusL2) :
    Measurable (fun ω => (physicalScreeningPath m hm U ss).operator ω f) :=
  (physicalScreeningPath m hm U ss).operator_measurable f

/-- Lift the actual clamped Gaussian field to the measurable initial
effective-potential section. -/
def clampedScreeningInitial {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ} (hB : 0 ≤ B) (strength ε C : ℝ)
    (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ) : ScreeningPotentialSection Ω := by
  let Y : Ω × UnitTorus → ℝ := fun p => (clampedPotential B strength ε (ξ p.1) p.2).re
  have hEval (x : UnitTorus) : Measurable (fun ω => ξ ω x) :=
    (ContinuousMap.evalCLM ℂ x).continuous.measurable.comp hξ
  have hSwap : Measurable (fun p : UnitTorus × Ω => ξ p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (ξ ω).continuous) hEval
  have hJoint : Measurable (fun p : Ω × UnitTorus => ξ p.1 p.2) :=
    hSwap.comp (measurable_snd.prodMk measurable_fst)
  have hY : Measurable Y := by
    change Measurable (fun p : Ω × UnitTorus =>
      max (-B / ε ^ 2) (min (B / ε ^ 2) (coupling strength ε * (ξ p.1 p.2).re)))
    exact measurable_const.max (measurable_const.min
      (measurable_const.mul (Complex.continuous_re.measurable.comp hJoint)))
  exact ScreeningPotentialSection.initial Y hY (div_nonneg hB (sq_nonneg ε))
    (fun p => (Complex.abs_re_le_norm _).trans (clampedPotential_abs_le hB strength (ξ p.1) p.2)) C

theorem clampedScreeningInitial_operator_eq {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ} (hB : 0 ≤ B) (strength ε C : ℝ)
    (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ) (ω : Ω) :
    (clampedScreeningInitial hB strength ε C ξ hξ).operator ω =
      initialEffectivePotential B strength ε C (ξ ω) := by
  ext f : 1
  unfold initialEffectivePotential
  apply Lp.ext
  filter_upwards [(clampedScreeningInitial hB strength ε C ξ hξ).operator_coe ω f,
    torusMultiplication_coe (clampedPotential B strength ε (ξ ω) -
      ContinuousMap.const UnitTorus (C : ℂ)) f] with x hx hy
  rw [hx, hy, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  change (((clampedPotential B strength ε (ξ ω) x).re - C : ℝ) : ℂ) * f x = _
  rw [Complex.ofReal_sub]
  rfl

/-- The manuscript starts its geometric updates at a*r₀, with no update
for a remaining fractional interval. -/
def geometricScreeningSteps {r₀ a rFinal : ℝ} (hr : 0 < r₀) (ha : 1 < a) (B δ : ℝ) :
    Fin (screeningCount r₀ a rFinal) → ScreeningRadius :=
  fun i =>
    { radius := screeningRadius r₀ a (i.1 + 1)
      radius_pos := screeningRadius_pos hr (zero_lt_one.trans ha) _
      width := B * screeningRadius r₀ a (i.1 + 1)
      delta := δ }

local instance : IsProbabilityMeasure (volume : Measure UnitTorus) where
  measure_univ := by rw [torusVolume4]; norm_num

/-- Uniform torus centre and independent uniform activation mark. -/
def unitTorusMarkedCentreLaw : Measure (UnitTorus × ℝ) :=
  (volume : Measure UnitTorus).prod ActivationDecisionTree.uniformMark

instance : IsProbabilityMeasure unitTorusMarkedCentreLaw := by
  unfold unitTorusMarkedCentreLaw
  infer_instance

/-- The Poisson rate of candidate centres on the unit torus. -/
def ScreeningRadius.poissonRate (q : ScreeningRadius) (L : ℝ) : ℝ≥0 :=
  ⟨L ^ 2 * q.radius⁻¹ ^ 4, by positivity⟩

/-- Each path is evaluated under the product of the original noise law
and the independent, marked Poisson draws at all the finitely many
screening radii. -/
def physicalScreeningProductLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    Measure (Ω × (Fin n → UnitTorusCandidate)) :=
  P.prod (Measure.pi fun j => poissonCandidates unitTorusMarkedCentreLaw ((q j).poissonRate L))

instance physicalScreeningProductLaw_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) :
    IsProbabilityMeasure (physicalScreeningProductLaw P L q) := by
  let ν : Fin n → Measure UnitTorusCandidate :=
    fun j => poissonCandidates unitTorusMarkedCentreLaw ((q j).poissonRate L)
  letI : ∀ j : Fin n, IsProbabilityMeasure (ν j) :=
    fun j => poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q j).poissonRate L)
  letI : IsProbabilityMeasure (Measure.pi ν) := Measure.pi.instIsProbabilityMeasure ν
  change IsProbabilityMeasure (P.prod (Measure.pi ν))
  infer_instance

/-- Use the realized marked configuration at each successive radius.
This is the deterministic path map on the product sample space. -/
def physicalScreeningOnProduct {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) :
    ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate)) :=
  physicalScreeningPath m hm
    { value p := U.value (p.1.1,p.2)
      measurable_value := U.measurable_value.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      bound := U.bound
      bound_nonneg := U.bound_nonneg
      abs_le_bound p := U.abs_le_bound (p.1.1,p.2) }
    (List.ofFn fun i =>
      { radius := q i
        candidates := fun p => p.2 i
        measurable_candidates := (measurable_pi_apply i).comp measurable_snd })

theorem physicalScreeningOnProduct_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (f : UnitTorusL2) :
    Measurable (fun ω => (physicalScreeningOnProduct m hm U q).operator ω f) :=
  (physicalScreeningOnProduct m hm U q).operator_measurable f

end FixedMass
