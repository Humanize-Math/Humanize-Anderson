import Critical.SpatialRestartModerateMass
import Critical.TangentQuarticPrefix
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moduleUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moduleUniformProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000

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
open Alarm.OffBall.Source Alarm.OffBall Alarm.Mass.Force
variable {e : TailRange} {rates : Contact.Rates} {c δ D : ℝ}

theorem absorb (hξ : 0 < ξ) (U V : ℝ) :
    ∀ᶠ N in atTop, U*(V*N^(-2*ξ)) ≤ N^(-ξ)/2 := by
  filter_upwards [(tendsto_rpow_atTop hξ).eventually_ge_atTop (2*U*V),
    eventually_gt_atTop (1:ℝ)] with N hu hN
  have hn := zero_lt_one.trans hN
  have h := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ N^(-2*ξ))
  rw [← Real.rpow_add hn,show ξ + -2*ξ = -ξ by ring] at h
  linarith only [h]



private theorem field_ok (s : ℝ) (T : Z → UnitTorusOperator) (hm : ∀ f, Measurable fun z => T z f)
    {τ : ℝ} (ht₀ : 0 < τ) :
    Measurable (Function.uncurry (fun p : Edge => fun z : Z => s^6*‖physicalHeatSmoothedKernel ht₀ (T z) p‖)) := by
  have hh : Measurable (fun u : Edge × Z => physicalHeatSmoothedKernel ht₀ (T u.2) u.1) :=
    measurable_physicalHeatKernelField ht₀ T hm
  exact hh.norm.const_mul (s^6)

private theorem point_ok [IsProbabilityMeasure μ] (hs : 0 < s) {τ : ℝ} (ht₀ : 0 < τ)
    (T : Z → UnitTorusOperator) (p : Edge)
    (hp' : ∀ {z}, N^(-17/32:ℝ) ≤ z → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / s ≤ D*(1+Real.log N) →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp (dist u v/s) →
      μ.real {ω | 3*z/4 < physicalRoughKernelEnvelope ht₀ s (T ω) u v} ≤
        2*Real.exp (-(c*(N*R)*z^2)) + 1/N^100)
    (hn' : 0 < N) (hsep : dist p.1 p.2/s ≤ D*(1+Real.log N))
    {u : ℝ} (hu' : N^(-17/32:ℝ) ≤ u) (ht₁ : u ≤ 1)
    {R : ℝ} (hR₁ : 1 ≤ R) (hR₂ : R ≤ N) (hR₃ : R ≤ Real.exp (dist p.1 p.2/s)) :
    μ.real {z | u < s^6*‖physicalHeatSmoothedKernel ht₀ (T z) p‖} ≤
        2*Real.exp (-(c*(N*R)*u^2)) + 1/N^100 := by
  refine (measureReal_mono ?_).trans (hp' hu' ht₁ p.1 p.2 hsep hR₁ hR₂ hR₃)
  intro z hz
  have hh : u < s^6*‖physicalHeatSmoothedKernel ht₀ (T z) p‖ := hz
  have hvv : 1 ≤ (1+dist p.1 p.2/s)^16 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hu₀ : 0 ≤ u := (Real.rpow_nonneg hn'.le _).trans hu'
  change 3*u/4 < s^6*(1+dist p.1 p.2/s)^16*‖physicalHeatSmoothedKernel ht₀ (T z) p‖
  exact lt_of_le_of_lt (by linarith only [hu₀] : 3*u/4 ≤ u) (hh.trans_le
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ s^6) hvv) (norm_nonneg _)))
theorem envelope_drop [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 < R)
    (h₃ : ∀ p y : UnitTorus, compactTorusHeat4 1 (s^2/16) (p-y) ≤ R/s^4*Real.exp (-(dist p y / s)))
    (hs : 0 < s) (hA : 0 ≤ A) (hk : 0 < κ) (hg : 0 ≤ γ) (hg' : γ ≤ δ) (hkg : κ+γ ≤ 1)
    (hδ : 0 < δ) (hu : 4*δ ≤ b)
    (hC : 0 ≤ C) (x : UnitTorus) (h₂ : (∫ p, payment s κ δ x p ∂V₂) ≤ C*s^8)
    (hd' : 0 < bar K ξ N) (hn' : 0 < N) (hξ : 0 < ξ)
    (h₄ : ∀ {d : ℝ}, 0 ≤ d → ∀ {f : Z → ℝ}, Measurable f →
      (∀ z, f z ≤ A*Real.exp (-(b*d))) →
      (d ≤ D*(1+Real.log N) →
        ∀ {u}, N^(-17/32:ℝ) ≤ u → u ≤ 1 →
        ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp d →
          μ.real {z | u < f z} ≤ 2*Real.exp (-(c*(N*R)*u^2)) + 1/N^100) →
      (∫ z, extra f (bar K ξ N*Real.exp (-(2*δ*d))) z ∂μ) ≤
        arrival A ξ * bar K ξ N * N^(-2*ξ) * Real.exp (-(2*δ*d)))
    (h₅ : C*(arrival A ξ*N^(-2*ξ)) ≤ N^(-ξ)/2)
    {y : Contact Z β} (hs'' : y.a = matrixHeat G hG) (hys : y.S = s^2)
    {τ : ℝ} (ht₀ : 0 < τ) (ht₀' : τ = s^2/16)
    (hm : ∀ f, Measurable fun z => y.field z f)
    (hl' : ∀ z, KernelCost ht₀ s A b (y.field z))
    (hp' : ∀ {z}, N^(-17/32:ℝ) ≤ z → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / s ≤ D*(1+Real.log N) →
      ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp (dist u v/s) →
      μ.real {ω | 3*z/4 < physicalRoughKernelEnvelope ht₀ s (y.field ω) u v} ≤
        2*Real.exp (-(c*(N*R)*z^2)) + 1/N^100) :
    ∃ E, μ.real E ≤ N^(-ξ)/2 ∧ ∀ z ∉ E,
      ∀ p q : UnitTorus, s^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (p,q)‖ ≤
        R^2*(C+1)*Stay.Source.Moderate.gain^64*bar K ξ N*Real.exp (weight s κ γ x p q) := by
  let F (p : Edge) (z : Z) := s^6*‖physicalHeatSmoothedKernel ht₀ (y.field z) p‖
  have hF : Measurable (Function.uncurry F) :=
    field_ok s y.field hm ht₀
  have hF' (p : Edge) : Measurable (F p) := by
    have hh := hF.comp (show Measurable fun z : Z => (p,z) from measurable_const.prodMk measurable_id)
    exact hh
  have hF'' (z : Z) : Continuous fun p => F p z :=
    continuous_const.mul (continuous_physicalHeatSmoothedKernel ht₀ (y.field z)).norm
  have hl₀ (p : Edge) (z : Z) : F p z ≤ A*Real.exp (-(b*(dist p.1 p.2/s))) := by
    have hh := hl' z p.1 p.2
    rw [Alarm.OffBall.Source.edge,neg_mul] at hh
    exact hh
  have hc₀ (p : Edge) (z : Z) : F p z ≤ A*Real.exp (-(2*δ*(dist p.1 p.2/s))) := by
    exact (hl₀ p z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith : 2*δ ≤ b) (by positivity)))) hA)
  have hadd : 0 ≤ arrival A ξ * N^(-2*ξ) := by unfold arrival;positivity
  obtain ⟨E,hE,hgood⟩ := overrun (μ:=μ) (F:=F) (A:=A) (γ:=γ) (κ:=κ) hs hk.le hδ hg' hC hadd hA hd' x h₂
    hF hc₀ (fun p => by
      rw [mul_right_comm (arrival A ξ)]
      refine h₄ (d:=dist p.1 p.2/s) (f:=F p) (by positivity) (hF' p) (hl₀ p) ?_
      intro hsep u hu' ht₁ R hR₁ hR₂ hR₃
      exact point_ok (μ:=μ) hs ht₀ y.field p hp' hn' hsep hu' ht₁ hR₁ hR₂ hR₃)
    hF''
  refine ⟨E,hE.trans h₅,?_⟩
  intro z hz p v
  refine (raw (y:=y) (G:=G) (hG:=hG) hs hk.le hg hkg x hR h₃ ht₀ ht₀' hs'' hys z p v).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hbase : (∫ p, density s κ γ x ht₀ (y.field z) p ∂V₂) ≤ (C+1)*bar K ξ N*s^8 := by
    unfold density
    exact hgood z hz
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase
    (by positivity : 0 ≤ R^2/s^8)) (by positivity : 0 ≤ Stay.Source.Moderate.gain^64)).trans_eq ?_
  rw [div_mul_eq_mul_div,show R^2*((C+1)*bar K ξ N*s^8) = R^2*((C+1)*bar K ξ N)*s^8 by ring,
    mul_div_cancel_right₀ _ (by positivity)]
  ring

theorem uniform_cut (h : PeelControl W₀ φ q m L B J rates e)
    (hp : m.Profiles) (hv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {κ γ : ℝ}, 0 < κ → 0 ≤ γ → γ ≤ δ → κ+γ ≤ 1 →
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 10 →
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m} {t : ℝ} {j i : ℕ},
      a.i.length = N → AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      priorSafe a P j → nearCap a P (rates.height φ β J*a.i.variance)
        (coupling a.i.strength a.i.ε) j t → a.τ ≤ quarterTime t i →
      ∀ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y →
      ∀ x : UnitTorus, ∃ E, (supply P).real E ≤ N^(-ξ)/2 ∧ ∀ z ∉ E,
      ∀ p q : UnitTorus, (stepRadius t i)^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (p,q)‖ ≤
        C*bar K ξ N*Real.exp (weight (stepRadius t i) κ γ x p q) := by
  obtain ⟨A,b,hA,hb',h₀⟩ := AdmissibleRecord.course_kernel
    (W := W₀) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨c,hc,h₁⟩ := PointCut.moderate_points h hp hv hl hb he
  let D := 4/b
  let δ := min (b/4) (min (1/4) (1/(128*D)))
  let K := 4/c
  have hD : 0 < D := by unfold D;positivity
  have hδ : 0 < δ := by unfold δ;positivity
  have hK : 0 < K := by unfold K;positivity
  have hK' : 4 ≤ c*K := by unfold K;rw [mul_div_cancel₀ _ hc.ne']
  have hu : 4*δ ≤ b := by linarith only [show δ ≤ b/4 from min_le_left _ _]
  have hw : 4 ≤ b*D := by unfold D;rw [mul_div_cancel₀ _ hb'.ne']
  have hn : 4*δ ≤ 1 := by linarith only [show δ ≤ 1/4 from (min_le_right _ _).trans (min_le_left _ _)]
  have hd : 128*δ*D ≤ 1 := by
    have hh : δ ≤ 1/(128*D) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  refine ⟨δ,hδ,?_⟩
  intro κ γ hk hg hg' hkg
  obtain ⟨C,hC,h₂⟩ := payment_cost hk hδ
  obtain ⟨R,hR,h₃⟩ := heat_density
  let g := Stay.Source.Moderate.gain
  have hG' : 0 < g := Stay.Source.Moderate.gain_pos
  refine ⟨K,R^2*(C+1)*g^64,hK,by positivity,?_⟩
  intro ξ hξ hx
  filter_upwards [h₀,h₁ hD.le,tail_charge (μ:=supply P) hA hc hK hK' hξ hx hδ hu hw hn hd,
    absorb hξ C (arrival A ξ),eventually_gt_atTop (1:ℝ)] with N h₀' h₁' h₄ h₅ hN
  have hn' := zero_lt_one.trans hN
  have hd' := bar_pos hK hξ hN
  intro a t j i hM ha hf hsafe hcap hi y hy x
  let s := stepRadius t i
  have hs : 0 < s := step_pos _ _
  let l := lastAt a.r j (s^2)
  have hj : l ≤ j := last_le a.r j _
  obtain ⟨hy',hr'⟩ := age_arc hf hi
  have ht : -y.s = Real.log s := by
    refine Real.exp_injective ?_
    rw [Real.exp_log hs]
    exact (sq_eq_sq₀ (Real.exp_pos _).le hs.le).mp hy.time
  have ht' : Real.exp (-y.s) = s := by rw [ht,Real.exp_log hs]
  have hyl : -y.s ∈ a.r.arc l := ht.symm ▸ hy'
  have hc' := MeanPath.earlier hcap hj hyl (ht.trans_le hr')
  have hf' : courseField a l (-y.s) = y.field := by
    funext z
    rw [courseField,←hy.symbol,←hy.phase,y.arc_field]
  have hrad : radiusTime (-y.s) = s^2 := by
    change Real.exp (-y.s)^2 = s^2
    rw [ht']
  let ht₀ := peeling (-y.s)
  have ht₀' : radiusTime (-y.s)/16 = s^2/16 := by rw [hrad]
  obtain ⟨hs',hm,hk'⟩ := h₀' hM ha (hj.trans hf.bound) hyl
  have hl' := hk' ht₀ (by rw [hrad,ht'];ring)
  have hp' := fun {z : ℝ} => h₁' hM ha (hj.trans hf.bound) (fun u hu => hsafe u (hu.trans_le hj)) hyl hc' (z:=z)
  rw [ht'] at hs'
  rw [hf'] at hm
  rw [ht',hf'] at hl' hp'
  obtain ⟨M,hM',_,ha'⟩ := ha.origin.represent j
  have hs'' : y.a = matrixHeat M hM' := hy.symbol.trans ha'
  exact envelope_drop hR (h₃ hs hs') hs hA hk hg hg' hkg hδ hu hC x (h₂ hs x)
    hd' hn' hξ h₄ h₅ hs'' hy.time ht₀ ht₀' hm hl' hp'

end Moderate
end Critical.Shield.Spatial.Quartic
