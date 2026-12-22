import Critical.AlarmFluxAverage

/-! The averaged marked form on every smooth real window probe differs
from its own constant mode by one order in the time ratio. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open scoped ComplexConjugate
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

open Trajectory.FirstContact.Contact Scan Collar
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


def meanJ (r : Scan.Track v) (j : ℕ) (x : ℝ) :=
  ∫ z, (⟪unitVector,J r j x z unitVector⟫_ℂ).re ∂supply P

theorem controlJ (r : Scan.Track v) (ho : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (hj : j ≤ r.k) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    HeatBudget.Controlled (J r j x) ∧ (∀ s : ℝ, Force.Stationary (supply P) (J r j x) s) := by
  obtain ⟨A,hA,hb⟩ := Mark.bounded r ho hj
  obtain ⟨T,hm,he,ht⟩ := form_tape r ho hmv hj hx
  exact ⟨⟨J_meas r ho hj hx,⟨A,hA,fun z g =>
    ((J r j x z).le_opNorm g).trans (mul_le_mul_of_nonneg_right (hb _ hx z).1 (norm_nonneg _))⟩,
    fun z => Flux.symmetric ho (hj.trans r.prior) hx z true⟩,
    Force.tape_stationary W φ v.p.i m v.p.r j T hm he ht⟩

theorem shape (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∃ C N : ℝ, 0 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {a : Visit (law P : Measure (Space Ω)) s}, a.p.Origin W φ L B → N ≤ a.p.i.length →
      ∀ (r : Scan.Track a) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {t : ℝ} (ht : 0 < t), t = 1/4 * radiusTime x → ∀ (f : UnitTorusDomain) (F : ContinuousMap UnitTorus ℝ),
      (∀ᵐ y ∂ν, (f:UnitTorusL2) y = (F y:ℂ)) →
      let S := torusFourierHeat (L := 1) t ht.le
      |(∫ z, (⟪S f,J r j x z (S f)⟫_ℂ).re ∂supply P) - meanJ r j x * ‖(f:UnitTorusL2)‖^2| ≤
        C * radiusTime x * (2 * ‖(f:UnitTorusL2)‖ * ‖bareDomainOperator 1 f‖) := by
  obtain ⟨H,b,N,hH,hb,h₀⟩ := Mark.tape_sources (L := L) (B := B) W φ m h
    (by norm_num : (0:ℝ) < 1/4) (1/4)
  obtain ⟨C,hC,hc⟩ := second_moment hb hH
  refine ⟨C,N,hC,?_⟩
  intro s a ho hn r j hj x hx t ht ht' f F hf S
  have ht₁ : 4*t ≤ 1 := by
    rw [ht',show 4*(1/4*radiusTime x) = radiusTime x by ring]
    exact (r.interval hx).2.trans (a.p.r.unit _ ((hj.trans r.prior).trans_lt a.inside))
  obtain ⟨T,_,hT,hv⟩ := h₀ ho hn r j hj x hx ht ht'.ge ht'.le ht₁
  obtain ⟨hd,hs⟩ := controlJ r ho hmv hj hx
  obtain ⟨U,hu⟩ := hd.avg_exists (supply P)
  have he (y : UnitTorus) : |(physicalHeatSmoothedKernel ht U (0,y)).re| ≤
      H*(Real.exp x)⁻¹^4*edge b (Real.exp x) 0 y := by
    unfold physicalHeatSmoothedKernel
    rw [averaged (supply P) hd hu,← Real.norm_eq_abs]
    let w := Real.exp x
    have hw : 0 < w := Real.exp_pos x
    refine (norm_integral_le_of_norm_le
      (integrable_const (H*w⁻¹^4*edge b w 0 y)) (.of_forall fun z => ?_)).trans_eq ?_
    · have h₁ := hT.edges (m.data W φ a.p.i a.p.r j z) 0 y
      change |(T ∘ m.data W φ a.p.i a.p.r j) z (0,y)| ≤ _ at h₁
      rw [← hv] at h₁
      change |(radiusTime x)⁻¹ * raw ht (J r j x z) (0,y)| ≤ _ at h₁
      rw [abs_mul,abs_of_pos (inv_pos.mpr (pos x))] at h₁
      rw [Real.norm_eq_abs]
      change |raw ht (J r j x z) (0,y)| ≤ _
      refine (show |raw ht (J r j x z) (0,y)| ≤
        w^2 * (H*w⁻¹^6*edge b w 0 y) from (inv_mul_le_iff₀ (pos x)).mp h₁).trans_eq ?_
      field_simp
      ring
    · rw [integral_const,measureReal_univ_eq_one,one_smul]
  unfold meanJ
  rw [← averaged (supply P) hd hu,← averaged (supply P) hd hu]
  exact (mean_error ht U (flat_of_average (supply P) ht hu hs) f F hf).trans
    (mul_le_mul_of_nonneg_right (hc (Real.exp_pos _) _
      (Complex.continuous_re.comp ((continuous_physicalHeatSmoothedKernel ht U).comp
        (continuous_const.prodMk continuous_id))) he) (by positivity))

end Critical.Shield.Alarm.OffBall.Source.Mark
