import Critical.TangentQuarticUnion
import Critical.AlarmScalePeel
import Critical.SpatialKernelPrices
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticRegularProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Stay

theorem raw_op (y : Contact Z β) (z : Z) :
    ‖y.reserved (le_refl (1/4:ℝ)) * potential y.unsmoothed y.S z *
      y.reserved (le_refl (1/4:ℝ))‖ ≤ 64*(1/β+1) := by
  have hh : ‖y.reserved (le_refl (1/4:ℝ))‖ ≤ (y.S/8)⁻¹ :=
    torusFourierMultiplier_norm_le _ _ _
  have hs := y.positive
  have hb := y.pos
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hh (y.raw_bound z) (norm_nonneg _) (by positivity))) hh
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem raw_modulus (hb : 0 < β) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ (y : Contact Z β), y.S = s^2 → ∀ (z : Z), ∀ p q p' q' : UnitTorus,
      dist p p' ≤ s → dist q q' ≤ s →
      s^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (p,q) -
        y.rawKernel (le_refl (1/4:ℝ)) z (p',q')‖ ≤ D*(dist p p'/s + dist q q'/s) := by
  obtain ⟨C,hC,hHeat⟩ := exists_integral_abs_unitTorusHeat_firstDifference_le
    (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨U,hU,hV⟩ := exists_physicalHeatVector_norm_le_inverse
  let A := U*(32:ℝ)*(64*(1/β+1)*(U*32))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A*C,by positivity,?_⟩
  intro s hs hu y ht z p q p' q' hp hq
  let V := y.reserved (le_refl (1/4:ℝ)) * potential y.unsmoothed y.S z *
      y.reserved (le_refl (1/4:ℝ))
  have hv : ‖V‖ ≤ 64*(1/β+1) := raw_op y z
  have h₀ : 0 < 1/32*s^2 := by positivity
  have h₁ : 1/32*s^2 ≤ 1 := by nlinarith only [hs,hu]
  have hbase (u v : UnitTorus) : ‖physicalHeatSmoothedKernel h₀ V (u,v)‖ ≤ A/s^4 := by
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hV h₀ h₁ u)
      ((V.le_opNorm _).trans (mul_le_mul hv (hV h₀ h₁ v)
        (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_)
    unfold A
    field_simp
    ring_nf
    exact .inl trivial
  have hl := norm_physicalHeatSmoothedKernel_sub_le_L1_probes h₀ h₀ V p q p' q'
    (by positivity) hbase
  letI : Fact (0 < (1:ℝ)/s) := ⟨by positivity⟩
  have hL : 2*Real.sqrt (4*(1/32)) ≤ 1/s := by
    refine le_trans ?_ ((le_div_iff₀ hs).mpr (by rw [one_mul]; exact hu) : (1:ℝ) ≤ 1/s)
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ)/2 ∧ 4*(1/32) ≤ (1/2:ℝ)^2 by norm_num)
    linarith only [h]
  have hUL := add_le_add (hHeat hs hL p p' hp) (hHeat hs hL q q' hq)
  have he {t t' : ℝ} (h : 0 < t) (h' : 0 < t') (heq : t = t') :
      physicalHeatSmoothedKernel h V = physicalHeatSmoothedKernel h' V := by subst t'; rfl
  rw [he (add_pos h₀ h₀) y.strip_pos (by rw [Contact.strip,ht]; ring)] at hl
  rw [norm_sub_rev] at hl
  refine (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hUL
    (by positivity))) (by positivity : 0 ≤ s^4)).trans_eq ?_
  change s^4*(A/s^4*(C*(dist p p'/s)+C*(dist q q'/s))) = _
  field_simp
  ring


end Critical.Shield.Spatial.Quartic
