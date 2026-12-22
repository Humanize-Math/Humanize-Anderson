import Critical.TransitBoardJumpPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jumpAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open LinearFlow
variable {ℓ : ℕ}

namespace DeckFace
section
variable {X : ℝ} (p : g.DeckFace (-N/100) ℓ) (h : g.Room w) (b : g.ModeScale X N)

open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)


variable {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ}

theorem scaled_secant_meas (v : Input) (k : Grid 4) :
    ∀ᶠ u in 𝓝 (0:ℝ), Measurable (p.modeSecant h v k u) := by
  obtain ⟨_,_,hm⟩ := p.fixed_bounded h v k
  filter_upwards [hm] with u hu
  exact ((p.mode_meas _ _).sub hu.1).div_const _

include b in
theorem scaled_mode_secants (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      Integrable (fun z => (F z*p.modeSecant h v k u z)^2) ν₀ ∧
      (∫ z, (F z*p.modeSecant h v k u z)^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
  obtain ⟨R,hr,hr',he⟩ := scale_window h
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  obtain ⟨_,_,hm'⟩ := p.fixed_bounded h v k
  have hg := Frozen.secure_near (p.mode_frame h).1 (room_small h) (kinetic v.2.1)
  have hc := (ht.eventually (hw.and he)).and (hm'.and hg)
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hh hu
  obtain ⟨⟨f,hh⟩,⟨h₁,_⟩,h₂⟩ := hh
  obtain ⟨hi,hd⟩ := p.scaled_weighted_square h b ha hk hm hf f h₂ h₁ hr hr' (hh f) (he.self_of_nhds h)
  simp only [modeSecant,← mul_div_assoc,div_pow]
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

private theorem second_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℝ} {U : ℕ → Ω → ℝ}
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
 
include b in
theorem scaled_mode_square (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8) :
    let E := h.safe (ℓ)
    IntegrableOn (fun z => F z*p.actualMode h v k z) E ν₀ ∧
    IntegrableOn (fun z => (F z*p.actualMode h v k z)^2) E ν₀ ∧
      (∫ z in E, (F z*p.actualMode h v k z)^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
  intro E
  let θ (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 0 < 1/((n:ℝ)+1); positivity)⟩
  have hc := (p.scaled_mode_secants h b ha hw hv hk hm hf).and
    ((p.scaled_secant_meas h v k).filter_mono nhdsWithin_le_nhds)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (ht.eventually hc)
  let a := fun n => θ (n+n₀)
  let Y := fun n z => F z * p.modeSecant h v k (a n) z
  let d := fun z => F z * p.actualMode h v k z
  have hi (n : ℕ) : Integrable (fun z => Y n z^2) ν₀ := (h₀ _ (Nat.le_add_left n₀ n)).1.1
  have hb (n : ℕ) : (∫ z in E, Y n z^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) :=
    (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _) (hi n)).trans
      (h₀ _ (Nat.le_add_left n₀ n)).1.2
  have hs : ∀ᵐ z ∂(ν₀).restrict E, Tendsto (fun n => Y n z) atTop (𝓝 (d z)) :=
    (p.safe_limit (v:=v) h k hw (ht.comp (tendsto_add_atTop_nat n₀))).mono fun z hz =>
      tendsto_const_nhds.mul hz
  obtain ⟨hg,hg'⟩ := second_limit (fun n => (hi n).integrableOn (s := E)) hs hb
  refine ⟨?_,hg,hg'⟩
  have hm' : AEStronglyMeasurable d ((ν₀).restrict E) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hs
    exact (hm.mul (h₀ _ (Nat.le_add_left n₀ n)).2).aestronglyMeasurable
  refine (hg.add (integrable_const 1)).mono' hm' (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  change |d z| ≤ d z^2+1
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (d z+1/2)],
    by nlinarith only [sq_nonneg (d z-1/2)]⟩
open Tangent.Truncation
open Tangent (offsets)

include b in
theorem scaled_mode_average (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8)
    (hr : (ν₀).real (h.safe (ℓ))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      |(∫ z, F z*p.modeSecant h v k u z ∂ν₀) -
        (∫ z in h.safe (ℓ), F z*p.actualMode h v k z ∂ν₀)| ≤
        4*Real.exp (-A) := by
  let E := h.safe (ℓ)
  let Y := crudePrice m
  let M := Real.exp (Y*A)
  let T := Real.exp ((Y+1)*A)
  let ε := Real.exp (-A)
  let ρ := Real.exp (-(Y+2)*A)
  let d := fun z => F z*p.actualMode h v k z
  let f := fun u z => F z*p.modeSecant h v k u z
  have ht : 0 < T := Real.exp_pos _
  obtain ⟨h₁,h₂,h₃⟩ := p.scaled_mode_square h b ha hw hv hk hm hf
  have hd : Tendsto (fun u:ℝ × ℝ => |u.2|) (offsets (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [abs_zero] using
        (continuous_snd.abs.tendsto ((0:ℝ),(0:ℝ))).mono_left
          (show offsets (0:ℝ) ≤ 𝓝 ((0:ℝ),(0:ℝ)) from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact abs_pos.mpr hx
  have h₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), AEStronglyMeasurable (f u) ν₀ := by
    filter_upwards [(p.scaled_secant_meas h v k).filter_mono nhdsWithin_le_nhds] with u hu
    exact (hm.mul hu).aestronglyMeasurable
  have hg : Regular ν₀ (fun u:ℝ × ℝ => f |u.2|) 0 E d M ρ := by
    refine ⟨h.safe_meas p.bound,hr,h₁,h₂,h₃,hd.eventually h₀,?_⟩
    intro θ hθ
    exact (p.safe_limit (v:=v) h k hw (hd.comp hθ)).mono fun z hz => tendsto_const_nhds.mul hz
  have hc : Tendsto (fun t:ℝ => ((0:ℝ),t)) (𝓝[>] 0) (offsets (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds),by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (show 0 < u from hu).ne'⟩
  filter_upwards [h₀,p.scaled_mode_secants h b ha hw hv hk hm hf,
    hc.eventually (hg.compare ht (Real.exp_pos (-A))),self_mem_nhdsWithin] with u hu hx hh hu'
  change |(∫ z, cut T (f |u| z) ∂ν₀) - (∫ z in E, d z ∂ν₀)| ≤ ρ*T+ε+M/T at hh
  have hq : M/T = ε := by unfold M T ε;rw [← Real.exp_sub];congr 1;ring
  have hp : ρ*T = ε := by unfold ρ T ε;rw [← Real.exp_add];congr 1;ring
  rw [abs_of_pos (show 0 < u from hu'),hq,hp] at hh
  have hi : Integrable (f u) ν₀ := by
    refine (hx.1.add (integrable_const 1)).mono' hu (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    change |f u z| ≤ f u z^2+1
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (f u z+1/2)],
      by nlinarith only [sq_nonneg (f u z-1/2)]⟩
  have hs := Tangent.Truncation.cost (M:=M) ht (hi.integrableOn (s:=Set.univ))
    hx.1.integrableOn (by rw [setIntegral_univ]; exact hx.2)
  rw [setIntegral_univ,setIntegral_univ,hq,abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans ((add_le_add hs hh).trans_eq (by unfold ε;ring))

end

variable (p : g.DeckFace y ℓ) (h : g.Room w)
open LinearFlow.Meter

theorem secant_mean (v : Input) (k : Grid 4) :
    ∀ᶠ u in 𝓝 (0:ℝ),
    (∫ z, p.modeSecant h v k u z ∂ν₀) =
      ((∫ z, p.observedMode k (w+u • v) z ∂ν₀)-(∫ z, p.fixedMode h v k u z ∂ν₀))/u := by
  filter_upwards [(p.fixed_bounded h v k).moment ν₀] with u hu
  simp only [modeSecant,integral_div,
    integral_sub (p.mode_finite _ _) (hu.integrable (by norm_num))]

theorem frozen_translation (v : Input) (ht : radiusTime y ≤ 1) :
    ∀ᶠ u in 𝓝 (0:ℝ),
      |radiusTime y*((∫ z, p.fixedMode h v 0 u z ∂ν₀) -
        (∫ z, p.observedMode 0 w z ∂ν₀))| ≤
          (1024/β^2)*‖kinetic v.2.1‖*|u| := by
  let a := kinetic w.2.1
  let b := kinetic v.2.1
  have he (u : ℝ) : ‖a-(a+u • b)‖ = ‖b‖*|u| := by
    rw [show a-(a+u • b) = -(u • b) by abel,norm_neg,norm_smul,Real.norm_eq_abs,mul_comm]
  have hs : ∀ᶠ u : ℝ in 𝓝 0, ‖b‖*|u| ≤ 1/16 :=
    (continuous_const.mul continuous_abs).continuousAt.eventually
      (ge_mem_nhds (by norm_num : ‖b‖*|(0:ℝ)| < 1/16))
  have hd := (p.mode_frame h).1
  filter_upwards [Frozen.secure_near hd (room_small h) b,hs,
    (p.fixed_bounded h v 0).moment ν₀] with u hu hl hm
  rw [← integral_sub (hm.integrable (by norm_num)) (p.mode_finite _ _),← integral_const_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (fun z => ?_) : ∀ᵐ z ∂ν₀, ‖radiusTime y *
      (p.fixedMode h v 0 u z - p.observedMode 0 w z)‖ ≤ (1024/β^2)*‖b‖*|u|)).trans_eq (by simp [b])
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Mass.pos y),p.mode_read h]
  have hc := zero_move hd hu q.beta ht ((he u).le.trans hl) z
  rw [he,← mul_assoc] at hc
  exact hc

def scalarAt (a : Input) := radiusTime y * ∫ z, p.observedMode 0 a z ∂ν₀
theorem scalar_lipschitz (hw : ∀ᶠ u in 𝓝 w, g.Room u) :
    NearLip p.scalarAt w := by
  obtain ⟨K,hK,hs⟩ := p.mode_second
  obtain ⟨M,_,hu⟩ := p.uniform_mode
  have ht := Mass.pos y
  refine ⟨radiusTime y*Real.sqrt K+1,by positivity,{x | g.Room x},hw,?_⟩
  intro x hx z hz
  let F := p.observedMode 0
  have hf (u : Input) : MemLp (F u) 2 ν₀ := MemLp.of_bound
    (p.mode_meas _ _).aestronglyMeasurable M (.of_forall fun a => by
      rw [Real.norm_eq_abs]
      exact hu 0 u a)
  have hd := (hf x).sub (hf z)
  have he' : (∫ a, F x a - F z a ∂ν₀)^2 ≤ K * dist x z^2 := by
    have hh := variance_nonneg (F x - F z) ν₀
    rw [variance_def' hd] at hh
    exact (sub_nonneg.mp hh).trans (hs (show g.Room x from hx) (show g.Room z from hz) 0).2
  rw [Real.dist_eq,scalarAt,scalarAt,← mul_sub,abs_mul,abs_of_pos ht,
    ← integral_sub (p.mode_finite _ _) (p.mode_finite _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hK]
  exact he'

end DeckFace
end Gauge
end Critical.Shield.Method.Vary
