import Critical.TransitCloudSensor
import Critical.TangentFlowSensorLocal
import Critical.TransitEndSilent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flowMeasurementInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


namespace Room
open Metric Function
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "r" => Real.sqrt (s.grid.t (j+1))

private theorem score_price {n : ℕ} [NeZero n] (x u : Fin n → ℝ) :
    ‖fderiv ℝ score x u‖ ≤ ‖u‖ := by
  have hl : LipschitzWith 1 (score (m := n)) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    exact score_stable a b fun i => (norm_le_pi_norm (a-b) i)
  have he : ‖fderiv ℝ score x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ score x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

private theorem first_price {L H : ℝ} (hL : 0 ≤ L) (hs : Switch L) (hh : 0 < H)
    (x u : ℝ) : ‖fderiv ℝ (first H) x u‖ ≤ L/H*‖u‖ := by
  have hl : LipschitzWith ⟨L/H,by positivity⟩ (first H) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh]
      change L*(|a-b|/H) ≤ L/H*|a-b|
      exact le_of_eq (by ring)
  have he : ‖fderiv ℝ (first H) x‖ ≤ L/H := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ (first H) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

private theorem activate_price {L : ℝ} (hL : 0 ≤ L) (hs : Switch L)
    (η f g : C(UnitTorus,ℝ))
    (x : UnitTorus) : ‖activateRate η f g x‖ ≤ 2*L*‖g x‖ := by
  have hl : LipschitzWith ⟨2*L,by positivity⟩ ψ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      change L*(2*|a-b|) ≤ 2*L*|a-b|
      exact le_of_eq (by ring)
  let y := f x + Shield.j₀ (η x)
  have he : ‖fderiv ℝ ψ y‖ ≤ 2*L := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ ψ y).le_opNorm (g x)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))



theorem ball_sensor (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (V : Op)
    {R : ℝ} {a x : UnitTorus} (ha : dist a x ≤ R*(r))
    {F : UnitTorus → ℝ} (hf : ∀ y, 0 ≤ F y) (hi : Integrable F ν)
    (hu : h.mask j z a ≠ 0 → ∀ y, dist y a ≤ (r) → ‖h.vectorRate j z v V y‖ ≤ F y) :
    |h.maskRate j z v V a| ≤ responseGain m * (m.d.squareConstant/(r)^4) *
      ∫ y in ball x ((R+2)*(r)), F y ∂ν := by
  let L := switch_exists.choose
  have hL : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have hh := m.pos
  have hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  by_cases hb : h.mask j z a = 0
  · rw [h.inactive_rate j z v V a hb,abs_zero]
    exact mul_nonneg (mul_nonneg (responseGain_nonneg _)
      (div_nonneg m.d.squareConstant_nonneg (by positivity))) (integral_nonneg hf)
  have hc : 0 ≤ L/m.H := by positivity
  have he : ‖m.d.spread hr (h.outputRate j z v V) a‖ ≤ m.d.squareConstant/(r)^4 *
      ∫ y in ball x ((R+2)*(r)), L/m.H*F y ∂ν := by
    refine m.d.spread_local hr (Real.sqrt_le_one.mpr (s.grid.unit _ hj)) ha
      (hi.const_mul (L/m.H)) (fun y => mul_nonneg hc (hf y)) ?_
    intro y hy
    exact (first_price hL hs hh _ _).trans
      (mul_le_mul_of_nonneg_left ((score_price _ _).trans (hu hb y hy)) hc)
  rw [← Real.norm_eq_abs,Room.maskRate]
  rw [integral_const_mul] at he
  refine (activate_price hL hs _ _ _ _).trans
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*L)).trans_eq ?_)
  unfold responseGain L
  ring

theorem mask_local_moment (h : s.Room w) (hj : j < s.grid.k)
    (v : Input) (V : (ℕ → Ω) → Op)
    {E : Set (ℕ → Ω)} {p : ℕ} (hp : 0 < p) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (F : (ℕ → Ω) → UnitTorus → ℝ) (hm : Measurable (uncurry F)) (hf : ∀ z y, 0 ≤ F z y)
    (hb : ∀ z, ∃ d : ℝ, ∀ y, F z y ≤ d)
    (he : ∀ y, eLpNorm (fun z => F z y) p ((ν₀).restrict E) ≤ ENNReal.ofReal L)
    (x : UnitTorus) (hu : ∀ᵐ z ∂(ν₀).restrict E,
      ∀ a, dist a x ≤ R*(r) → h.mask j z a ≠ 0 →
        ∀ y, dist y a ≤ (r) → ‖h.vectorRate j z v (V z) y‖ ≤ F z y) :
    ∃ d : (ℕ → Ω) → ℝ, (∀ z,0 ≤ d z) ∧ AEStronglyMeasurable d ((ν₀).restrict E) ∧
      eLpNorm d p ((ν₀).restrict E) ≤
        ENNReal.ofReal (responseGain m * m.d.squareConstant * (2*(R+2))^4 * L) ∧
      ∀ z a, dist a x ≤ R*(r) → |h.maskRate j z v (V z) a| ≤ d z := by
  classical
  let C := responseGain m * (m.d.squareConstant/(r)^4)
  have hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hc : 0 ≤ C :=
    mul_nonneg (responseGain_nonneg _) (div_nonneg m.d.squareConstant_nonneg (by positivity))
  let S := ball x ((R+2)*(r))
  let Y := C • (fun z => ∫ y in S, F z y ∂ν)
  have hn : ∀ z, 0 ≤ Y z := fun z => mul_nonneg hc (integral_nonneg (hf z))
  have hy₀ : StronglyMeasurable (fun z => ∫ y in S, F z y ∂ν) :=
    hm.stronglyMeasurable.integral_prod_right'
  have hy : AEStronglyMeasurable Y ((ν₀).restrict E) :=
    hy₀.aestronglyMeasurable.const_smul C
  have hh : eLpNorm Y p ((ν₀).restrict E) ≤ ENNReal.ofReal
      (responseGain m * m.d.squareConstant * (2*(R+2))^4 * L) := by
    have hh := Shield.Density.integrate_restricted (P:=Seed.product P)
      ((ν).restrict S) F hm hf hL hb hp he
    unfold Y
    rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left hh (zero_le _)).trans ?_
    rw [← ENNReal.ofReal_mul hc,Measure.real,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Seed.ball_upper x (by positivity : 0 < (R+2)*(r))) hL)
      hc) (le_of_eq ?_))
    unfold C
    field_simp
    ring
  let B₀ (z : ℕ → Ω) := ∀ a, dist a x ≤ R*(r) → |h.maskRate j z v (V z) a| ≤ Y z
  let d (z) := if B₀ z then Y z else ‖h.maskRate j z v (V z)‖
  have hd : Y =ᵐ[(ν₀).restrict E] d := by
    filter_upwards [hu] with z hz
    obtain ⟨b,hb'⟩ := hb z
    have hi : Integrable (F z) ν := by
      have hm' : Measurable (F z) := hm.comp (measurable_const.prodMk measurable_id)
      exact (integrable_const b).mono' hm'.aestronglyMeasurable
        (.of_forall fun y => (Real.norm_of_nonneg (hf z y)).trans_le (hb' y))
    have hg : B₀ z := fun a ha => h.ball_sensor hj z v (V z) ha (hf z) hi (hz a ha)
    exact (if_pos hg).symm
  refine ⟨d,fun z => ?_,hy.congr hd,(eLpNorm_congr_ae hd).symm.trans_le hh,?_⟩
  · unfold d
    split
    · exact hn z
    · exact norm_nonneg _
  intro z a ha
  unfold d
  split
  · exact ‹B₀ z› a ha
  rw [← Real.norm_eq_abs]
  exact (h.maskRate j z v (V z)).norm_coe_le_norm a

end Room
end Gauge
end Critical.Shield.Method.Vary
