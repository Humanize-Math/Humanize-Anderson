import PaperAlignment.CommonPhiRestore

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiReturnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))
local notation "Input" => ℝ × State × State
open Method

namespace Interior
variable (h : Interior a L x) (v : State) (hl : 1 < L) (hu : L < n+2)
  (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
  {X : ℝ} (p : a.Account X)

include hl hu p in
theorem phiRestoredIncrements :
    let F := fun t => (h.phiPath hₐ hj hs v t).onSource W
    let Y := Real.exp (Gauge.historyExponent m*n)
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ M : (ℕ → Ω) → ℝ, MemLp M 2 μ ∧
      (∀ z, ‖(F t).bare.V z - (F 0).bare.V z‖ ≤ |t| * M z) ∧
      (∫ z, M z ^ 2 ∂μ) ≤ Y^2 * X^14 * speed x v ^ 2 := by
  intro F Y
  let g := h.origin hl hu
  obtain ⟨R,hR,hR',hr⟩ := g.scale_window
  have hg := hr.self_of_nhds g
  have he := (h.limit_ray v).eventually hr
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (h.positions v hl hu).filter_mono nhdsWithin_le_nhds,
    (h.open_ray v).filter_mono nhdsWithin_le_nhds,
    (h.distance v).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht k hi hd hn
  have h₀ : t ≠ 0 := hn
  let D := Position.charge X k g
  obtain ⟨hi₀,hb⟩ := Position.charge_second p k g hR hR' (ht k) hg
  have hm : Measurable D :=
    measurable_const.add (measurable_const.mul
      (((φ.measurable_sample (Seed.copy W 0) k.data.i.ε).sub
        (φ.measurable_sample (Seed.copy W 0) g.data.i.ε)).norm))
  have hi' : MemLp D 2 μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi₀
  let M z := (Y / |t|) * D z
  refine ⟨M,hi'.const_mul _,?_,?_⟩
  · intro z
    have hh := Position.phiCoversHistory p k g hₐ hj (restore W z)
    rw [k.phiIdentify hi.allowed (neg_neg _) rfl hₐ,g.phiIdentify h.allowed (neg_neg _) rfl hₐ] at hh
    unfold F M
    rw [h.phiPathOfAllowed hₐ hj hs t hi.allowed,h.phiPathZero,← mul_assoc,
      show |t| * (Y/|t|) = Y by field_simp]
    exact hh
  · have hh : (∫ z, D z ^ 2 ∂μ) ≤ X^14 * (|t| * speed x v)^2 :=
      hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd _) (by positivity))
    unfold M
    simp_rw [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
    have ht' := abs_ne_zero.mpr h₀
    field_simp
    simp only [mul_pow,sq_abs]
    ring

#print axioms phiRestoredIncrements
end Interior
end Critical.Shield.Prescribed
