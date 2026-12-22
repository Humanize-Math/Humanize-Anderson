import PaperAlignment.FixedPrice
import PaperAlignment.FixedJetLimit

/-! Quadratic domination for the difference quotients and their
almost sure limits at fixed measurement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

variable (hmatrix : ∀ᶠ u in 𝓝 w, Allows β u x₀)

include h hx₀ hmatrix in
theorem fixed_screen_meas (hw : ∀ᶠ u in 𝓝 w, g.Room u) (v : Input) (k : Grid 4) :
    ∀ᶠ u in 𝓝 (0:ℝ), Measurable (p.testSecant x₀ w v k u) := by
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  filter_upwards [ht.eventually (hw.and hmatrix)] with u hu
  exact ((p.atMatrix_meas hu.1 hu.2 k).sub (p.atMatrix_meas h hx₀ k)).div_const _

include h b hx₀ hmatrix in
theorem fixed_screen_secants (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      Integrable (fun z => (F z*p.testSecant x₀ w v k u z)^2) ν₀ ∧
      (∫ z, (F z*p.testSecant x₀ w v k u z)^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  have hc := ht.eventually ((hw.and he).and hmatrix)
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hh hu
  obtain ⟨⟨f,hh⟩,h₂⟩ := hh
  obtain ⟨hi,hd⟩ := p.fixed_screen_weight_square h b hx₀ ha hk hm hf f h₂ hr hr' (hh f) (he.self_of_nhds h)
  simp only [testSecant,← mul_div_assoc,div_pow]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_div_assoc]
  have hc' : u^2 * ‖v‖^2 / u^2 = ‖v‖^2 :=
    mul_div_cancel_left₀ _ (pow_ne_zero _ (show (0:ℝ) < u from hu).ne')
  rw [hc',b.account.ambient]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have ht' : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right ht' g.pos.le]

open scoped ENNReal

private theorem fixed_second_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℝ} {U : ℕ → Ω → ℝ}
    {V : Ω → ℝ} (hi : ∀ n, Integrable (fun z => U n z ^ 2) μ)
    (hs : ∀ᵐ z ∂μ, Tendsto (fun n => U n z) atTop (𝓝 (V z)))
    (hb : ∀ n, (∫ z, U n z ^ 2 ∂μ) ≤ M) :
    Integrable (fun z => V z ^ 2) μ ∧ (∫ z, V z ^ 2 ∂μ) ≤ M := by
  have hd : 0 ≤ M := (integral_nonneg (fun _ => sq_nonneg _)).trans (hb 0)
  have ht : ∀ᵐ z ∂μ, Tendsto (fun n => U n z^2) atTop (𝓝 (V z^2)) :=
    hs.mono fun _ hz => hz.pow 2
  have hm : AEStronglyMeasurable (fun z => V z^2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht
  have hu : (∫⁻ z, ENNReal.ofReal (V z^2) ∂μ) ≤ ENNReal.ofReal M := by
    have he : (fun z => ENNReal.ofReal (V z^2)) =ᵐ[μ]
        (fun z => liminf (fun n => ENNReal.ofReal (U n z^2)) atTop) :=
      ht.mono fun _ hz => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
    rw [liminf_eq_iSup_iInf_of_nat]
    refine iSup_le fun n => iInf₂_le_of_le n le_rfl ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hz : Integrable (fun z => V z^2) μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
      (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hz,(ENNReal.ofReal_le_ofReal_iff hd).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hz (.of_forall fun _ => sq_nonneg _)]
  exact hu

include h b hx₀ hmatrix in
theorem fixed_screen_square (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8) :
    let E := h.safe (g.grid.firstFace (-N/100))
    IntegrableOn (fun z => F z*p.testActual h hx₀ v k z) E ν₀ ∧
    IntegrableOn (fun z => (F z*p.testActual h hx₀ v k z)^2) E ν₀ ∧
      (∫ z in E, (F z*p.testActual h hx₀ v k z)^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
  intro E
  let θ (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 0 < 1/((n:ℝ)+1); positivity)⟩
  have hc := (p.fixed_screen_secants h b hx₀ hmatrix ha hw hv hk hm hf).and
    ((p.fixed_screen_meas h hx₀ hmatrix hw v k).filter_mono nhdsWithin_le_nhds)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (ht.eventually hc)
  let a := fun n => θ (n+n₀)
  let Y := fun n z => F z * p.testSecant x₀ w v k (a n) z
  let d := fun z => F z * p.testActual h hx₀ v k z
  have hi (n : ℕ) : Integrable (fun z => Y n z^2) ν₀ := (h₀ _ (Nat.le_add_left n₀ n)).1.1
  have hb (n : ℕ) : (∫ z in E, Y n z^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) :=
    (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _) (hi n)).trans
      (h₀ _ (Nat.le_add_left n₀ n)).1.2
  have hs : ∀ᵐ z ∂(ν₀).restrict E, Tendsto (fun n => Y n z) atTop (𝓝 (d z)) :=
    (p.fixed_screen_safe (v:=v) h hx₀ k hw hmatrix (ht.comp (tendsto_add_atTop_nat n₀))).mono fun z hz =>
      tendsto_const_nhds.mul hz
  obtain ⟨hg,hg'⟩ := fixed_second_limit (fun n => (hi n).integrableOn (s := E)) hs hb
  refine ⟨?_,hg,hg'⟩
  have hm' : AEStronglyMeasurable d ((ν₀).restrict E) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hs
    exact (hm.mul (h₀ _ (Nat.le_add_left n₀ n)).2).aestronglyMeasurable
  refine (hg.add (integrable_const 1)).mono' hm' (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  change |d z| ≤ d z^2+1
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (d z+1/2)],
    by nlinarith only [sq_nonneg (d z-1/2)]⟩


end Shot
end Gauge
end Critical.Shield.Method.Vary
