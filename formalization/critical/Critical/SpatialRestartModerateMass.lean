import Critical.SpatialRestartModerateRelay
import Critical.SpatialRestartModerateTail
import Critical.TangentQuarticMass
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moduleMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moduleMassProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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




open Reset Method.MeanPath Deep


open scoped ENNReal
local notation "V₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

namespace Moderate
variable {δ D : ℝ} [IsProbabilityMeasure μ]

def payment (s κ δ : ℝ) (x : UnitTorus) (p : Edge) :=
  Real.exp (-(κ*(dist x p.1/s)+δ*(dist p.1 p.2/s)))

theorem payment_int (x : UnitTorus) : Integrable (payment s κ δ x) V₂ :=
  (show Continuous (payment s κ δ x) by unfold payment; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem radial (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s : ℝ}, 0 < s → ∀ u : UnitTorus,
      (∫ v, Real.exp (-(δ * (dist u v / s)))) ≤ B*s^4 := by
  obtain ⟨B,hB,h⟩ := window_L1 (show 0 < 6*δ by positivity)
  refine ⟨B,hB,fun {s} hs u => ?_⟩
  refine le_trans (le_of_eq ?_) (h hs u)
  apply integral_congr_ae
  filter_upwards with v
  unfold window
  rw [dist_comm u v]
  congr 1
  ring

theorem payment_cost (hk : 0 < κ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 < s → ∀ x, (∫ p, payment s κ δ x p ∂V₂) ≤ C*s^8 := by
  obtain ⟨B,hB,hb⟩ := radial hk
  obtain ⟨D,hD,hd⟩ := radial hδ
  refine ⟨B*D,by positivity,?_⟩
  intro s hs x
  have hi := payment_int (s:=s) (κ:=κ) (δ:=δ) x
  have hj : Integrable (fun u => Real.exp (-(κ*(dist x u/s)))) ν :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hj.mul_const (D*s^4)) ?_).trans ?_
  · intro u
    simp only [payment,neg_add,Real.exp_add,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hd hs u) (Real.exp_pos _).le
  · rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (hb hs x) (by positivity : 0 ≤ D*s^4)).trans_eq (by ring)

theorem weighted_drop (hs : 0 < s) (hδ : γ ≤ δ) (x : UnitTorus) (p : Edge) :
    Real.exp (-weight s κ γ x p.1 p.2)*Real.exp (-(2*δ*(dist p.1 p.2/s))) ≤ payment s κ δ x p := by
  unfold weight payment
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hδ
    (by positivity : 0 ≤ dist p.1 p.2/s)]

theorem overrun (hs : 0 < s) (hk : 0 ≤ κ) (hδ : 0 < δ) (hg : γ ≤ δ)
    (_hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hd : 0 < d) (x : UnitTorus)
    (hP : (∫ p, payment s κ δ x p ∂V₂) ≤ C*s^8)
    {F : Edge → Z → ℝ}
    (hm : Measurable (Function.uncurry F))
    (hf : ∀ p z, F p z ≤ A*Real.exp (-(2*δ*(dist p.1 p.2/s))))
    (he : ∀ p, (∫ z, extra (F p) (d*Real.exp (-(2*δ*(dist p.1 p.2/s)))) z ∂μ) ≤
      D*d*Real.exp (-(2*δ*(dist p.1 p.2/s))))
    (hc : ∀ z, Continuous fun p => F p z) :
    ∃ E, μ.real E ≤ C*D ∧ ∀ z ∉ E,
      (∫ p, Real.exp (-weight s κ γ x p.1 p.2)*F p z ∂V₂) ≤ (C+1)*d*s^8 := by
  let R (p : Edge) := Real.exp (-(2*δ*(dist p.1 p.2/s)))
  let B (p : Edge) := Real.exp (-weight s κ γ x p.1 p.2)
  let Y (q : Edge × Z) := B q.1 * extra (F q.1) (d*R q.1) q.2
  have hB : Continuous B := Real.continuous_exp.comp (weight_cont _ _ _ _).neg
  have hR : Continuous R := by unfold R;fun_prop
  have hm' : Measurable Y := (hB.measurable.comp measurable_fst).mul
    ((hm.sub ((hR.measurable.comp measurable_fst).const_mul d)).max measurable_const)
  have hy (q : Edge × Z) : 0 ≤ Y q :=
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hr (p : Edge) : B p*R p ≤ payment s κ δ x p := weighted_drop hs hg x p
  have hi : Integrable Y ((V₂).prod μ) := by
    refine (integrable_const A).mono' hm'.aestronglyMeasurable (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hy q)]
    have hu : extra (F q.1) (d*R q.1) q.2 ≤ A*R q.1 :=
      max_le ((sub_le_self _ (mul_nonneg hd.le (Real.exp_pos _).le)).trans (hf _ _))
        (mul_nonneg hA (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ B q.1 from (Real.exp_pos _).le)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hA ((hr _).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hj := payment_int (s:=s) (κ:=κ) (δ:=δ) x
  have htotal : (∫ q, Y q ∂((V₂).prod μ)) ≤ d*s^8*(C*D) := by
    rw [integral_prod _ hi]
    refine (integral_mono hi.integral_prod_left (hj.const_mul (D*d)) ?_).trans ?_
    · intro p
      simp only [Y,integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (he p) (by unfold B; positivity : 0 ≤ B p)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hr p) (by positivity)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ D*d)).trans_eq (by ring)
  let E := {z | d*s^8 ≤ ∫ p, Y (p,z) ∂V₂}
  refine ⟨E,?_,?_⟩
  · rw [integral_prod_symm _ hi] at htotal
    apply le_of_mul_le_mul_left _ (by positivity : 0 < d*s^8)
    exact (mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun z => integral_nonneg fun p => hy (p,z)) hi.integral_prod_right _).trans htotal
  intro z hz
  have h₁ : Integrable (fun p => B p*F p z) V₂ :=
    (hB.mul (hc z)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun p => Y (p,z)) V₂ :=
    (hB.mul (((hc z).sub (continuous_const.mul hR)).max continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono h₁ ((hj.const_mul d).add h₂) ?_).trans ?_
  · intro p
    have hh : F p z ≤ d*R p + extra (F p) (d*R p) z := by
      exact sub_le_iff_le_add'.mp (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ B p from (Real.exp_pos _).le)).trans ?_
    rw [mul_add,mul_left_comm (B p) d]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hr p) hd.le) _
  rw [integral_add' (hj.const_mul d) h₂,integral_const_mul]
  have hv : (∫ p, Y (p,z) ∂V₂) < d*s^8 := lt_of_not_ge hz
  linarith only [mul_le_mul_of_nonneg_left hP hd.le,hv]

end Moderate
end Critical.Shield.Spatial.Quartic
