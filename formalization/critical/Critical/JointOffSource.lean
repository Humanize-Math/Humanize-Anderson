import Critical.JointOffWeights
import FixedMass.PhysicalInitialQuadraticPairing

/-! Exact decomposition of a tested physical kernel into normalized
source cells. The pointwise moment bound is for the kernel in units
of the source radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

namespace Source

variable {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    {K : T → Test} {ρ R L A C : ℝ} {n k : ℕ}

def joint (K : T → Test) (v : (UnitTorus × UnitTorus) × T) := (K v.2) v.1

def cell (ρ R : ℝ) (K : T → Test) (ψ : Test) (u : Cubes n) (y : T) : ℝ :=
  physicalKernelSourceCellPairing (joint K) ψ (unitCoarseGridSource n u) y /
    ((ρ/R)^2*cellWeight R u)

def observed (μ : Measure Z) (Y : Z → T) (K : T → Test) (ψ : Test) : Z → ℝ :=
  centeredKernelStatistic μ (physicalKernelSourceCellPairing (joint (K ∘ Y)) ψ univ)

theorem measurable_cell (hK : Measurable (joint K)) (ρ R : ℝ) (ψ : Test) (u : Cubes n) :
    Measurable (cell ρ R K ψ u) :=
  (measurable_physicalKernelSourceCellPairing _ hK _ _).div_const _

omit [IsProbabilityMeasure μ] in
theorem decompose (hn : 0 < n) (hρ : 0 < ρ) (hr : 0 < R)
    {Y : Z → T} (hy : Measurable Y) (hK : Measurable (joint K)) (ψ : Test)
    (hi : ∀ u : Cubes n, Integrable (fun z => |cell ρ R K ψ u (Y z)|^1) μ) (z : Z) :
    observed μ Y K ψ z = ∑ u : Cubes n, (ρ/R)^2*cellWeight R u*
      (cell ρ R K ψ u (Y z) - ∫ v, cell ρ R K ψ u (Y v) ∂μ) := by
  let F (u : Cubes n) := physicalKernelSourceCellPairing (joint (K ∘ Y)) ψ
    (unitCoarseGridSource n u)
  let a (u : Cubes n) := (ρ/R)^2*cellWeight R u
  have ha (u : Cubes n) : 0 < a u := mul_pos (by positivity) (weight_pos R u)
  have he (u : Cubes n) (v) : cell ρ R K ψ u (Y v) = F u v/a u := rfl
  have hint (u : Cubes n) : Integrable (F u) μ := by
    have hh : Integrable (fun v => cell ρ R K ψ u (Y v)) μ := by
      apply (integrable_norm_iff ((measurable_cell hK _ _ _ _).comp hy).aestronglyMeasurable).mp
      simpa only [Real.norm_eq_abs,pow_one] using hi u
    have hu := hh.mul_const (a u)
    simpa only [he,div_mul_cancel₀ _ (ha u).ne'] using hu
  have h := unitCoarseGrid_partition hn
  unfold observed
  rw [← sum_centered_physicalKernelSourceCellPairing_eq_full (joint (K ∘ Y)) ψ
    (unitCoarseGridSource n) (measurableSet_unitCoarseGridSource n) h.1 h.2
    (fun p => (K (Y p)).continuous) hint z]
  apply Finset.sum_congr rfl
  intro u _
  change F u z - (∫ v, F u v ∂μ) = a u*_
  simp_rw [he,integral_div]
  rw [← sub_div,mul_div_cancel₀ _ (ha u).ne']

def envelopeAt (K : T → Test) (Y : Z → T) (ρ : ℝ) (x y : UnitTorus) (z : Z) :=
  physicalKernelScaleEnvelope ρ (joint (K ∘ Y)) ((x,y),z)

def scalar (C L : ℝ) (k p : ℕ) := C*(1+Real.log L)^k/L+(C/L)*p

def Moments (μ : Measure Z) (Y : Z → T) (K : T → Test) (ρ L C : ℝ) (k : ℕ) : Prop :=
  ∀ x y, ∀ p : ℕ, 0 < p → Integrable (fun z => |envelopeAt K Y ρ x y z|^p) μ ∧
    (∫ z, |envelopeAt K Y ρ x y z|^p ∂μ) ≤ scalar C L k p ^ p

theorem normalized : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {T Z : Type} [MeasurableSpace T] [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ],
    ∀ {ρ R L A C : ℝ} {n k : ℕ}, 0 < n → 0 < ρ → 0 < R → ρ ≤ R → 1/(n:ℝ) ≤ ρ →
    0 ≤ A → 0 ≤ C → 1 ≤ L →
    ∀ {Y : Z → T}, Measurable Y → ∀ {K : T → Test}, Measurable (joint K) →
    Moments μ Y K ρ L C k → ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ (A/R^2)*coarsePolynomialWeight R x) →
    ∀ u : Cubes n, ∀ p : ℕ, Integrable (fun z => |cell ρ R K ψ u (Y z)|^p) μ ∧
      (∫ z, |cell ρ R K ψ u (Y z)|^p ∂μ) ≤ scalar (D*A*C) L k p ^ p := by
  obtain ⟨D,hD,h⟩ := exists_integral_physicalKernelSourceCellPairing_normalized_pow_le
  refine ⟨D*3^6,by positivity,?_⟩
  intro T Z _ _ μ _ ρ R L A C n k hn hρ hr hle h₂ ha hc hl Y hy K hK hm ψ hψ u p
  letI : Fact (0 < 1/ρ) := ⟨by positivity⟩
  by_cases hp : p = 0
  · subst p
    simp
  have hlog := Real.log_nonneg hl
  have hb : 0 ≤ scalar C L k p := by unfold scalar; positivity
  have hK' : Measurable (joint (K ∘ Y)) :=
    hK.comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hp' := Nat.pos_of_ne_zero hp
  have hh := h μ hρ hr (by positivity : 0 ≤ A*3^6) (weight_pos R u) _ hK' ψ
    _ (measurableSet_unitCoarseGridSource n u) (grid_volume hn h₂ u).2
    (weight_inside hn hr h₂ hle hψ ha u) hb hp' (fun x y => hm x y p hp')
  exact ⟨hh.1,hh.2.trans_eq (by congr 1; unfold scalar; ring)⟩

end Source
end Critical.Shield.Alarm.OffBall


