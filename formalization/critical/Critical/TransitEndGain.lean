import Critical.TransitEndFeedback
import Critical.TransitBalanceRates

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndGainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)


open Alarm Trajectory.FirstContact
variable {J A ρ : ℝ} {e : TailRange} {rates : Contact.Rates}

private theorem end_small {S X K ρ : ℝ} (hK : 0 ≤ K) (hS : 1 ≤ S)
    (hx : S ≤ X) (hl : 32*K ≤ S) (hr : ρ < 1/512) :
    4*K/X^2 ≤ S^(-ρ)/8 := by
  have hp := zero_lt_one.trans_le hS
  have hh : S⁻¹ ≤ S^(-ρ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hS (by linarith only [hr])
  calc
    _ ≤ 4*K/S^2 := by gcongr
    _ ≤ S⁻¹/8 := by
      rw [inv_eq_one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hl hp.le]
    _ ≤ _ := by gcongr

/-- Two-sided mass sensitivity on the open segment.  The last shell may be
short and the endpoints are allowed to be degenerate.  The observation
uses the actual terminal operator and no unsmoothed fourth moments. -/
theorem measured_slope (hB : 0 < B) (norms : Collar.normalized m)
    (bounds : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) (|m.badRate|+12))
    (survey : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) rates e)
    (hρ : 0 < ρ) (hr' : ρ < 1/512) :
    ∀ᶠ j in atTop, ∀ l : ℕ, j ≤ l → ∀ {N : ℝ} (p : Record.Point N q.L),
      scale l ≤ N → N ≤ 2*scale l → matrixCube p.G ((10*s.δ)/256) →
      |p.i.y*Real.sqrt p.G.det/N-1| ≤ 1/Real.sqrt N →
      |p.i.y*Real.sqrt p.G.det/N-1| ≤ 2*d.s.β/1000 →
      ∀ {x ε : ℝ}, |x| ≤ q.L*Real.exp (2*N) →
      0 ≤ ε → matrixCube p.G ε → 512*ε/(5*s.δ)^3 ≤ (scale j)^(-ρ)/16 →
      q.ProbesAlong φ W d B s m (Half.Domain W φ m q.L B J A) p l (uIoo x p.c) →
      MassSlope (q.physicalMean φ W d B s m mesh l p.i p.G) (d.s.β*scale l) N
        ((1:ℝ)/4*(scale j)^(-ρ)) x p.c := by
  obtain ⟨d'⟩ := bounds.family
  obtain ⟨T,ht⟩ := eventually_atTop.mp (Half.balance bounds survey hB
    (by linarith only [hr']) (survey.late_cost hB d' hr'))
  obtain ⟨U,hu⟩ := eventually_atTop.mp (bounds.end_stage (add_nonneg q.hL zero_le_one) hB norms)
  obtain ⟨D,hd⟩ := s.setup.good
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop U),
    scale_tendsto.eventually (eventually_ge_atTop D),
    scale_tendsto.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (eventually_ge_atTop (32*s.setup.loss.K)),
    scale_tendsto.eventually (eventually_ge_atTop (8*(q.L+1+B+1)+2))]
    with j h₁ h₂ h₃ h₄ h₅ h₆
  intro l hj N p hlow hhi hnear he hy x ε hx hε hg hε' hp
  have hlo : scale l ≤ p.i.length := hlow.trans p.size.length.ge
  have hhi' : p.i.length ≤ 2*scale l := p.size.length.le.trans hhi
  have hr := Seed.mesh s.setup (add_nonneg q.hL zero_le_one) hB
    (h₆.trans (scale_mono hj)) hlo hhi'
  have hn := (hd _ (h₃.trans (scale_mono hj)) p.i hlo).2.1.1
  have hpr : Seed.Principal p.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hnear a b).trans (by linarith only [s.small])
  obtain ⟨J',a,b,K,C,D',hrd,hread⟩ := hu (scale l) (h₂.trans (scale_mono hj))
    (matrixCube_of_upper p.symm p.cube) hn (mesh l p.i hr) hlo hhi' hnear hpr hy
  have hw : 1 ≤ (N/(d.s.β*scale l))^(1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ (mul_pos s.beta (scale_pos l)),one_mul]
    exact (mul_le_of_le_one_left (scale_pos l).le s.short).trans hlow
  have hs := scale_pos j
  have hj' := (scale_mono hj).trans hlo
  have hw' := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hs.le (-ρ))
  apply q.marked_slope φ W d B s m mesh p l hr hn hB hrd.fit hpr hrd.good hnear norms
  intro h
  have hi : uIoo x p.c =ᵐ[(volume : Measure ℝ)] uIcc x p.c := Ioo_ae_eq_Icc
  filter_upwards [hi] with c hc
  intro hcx
  have hc' : c ∈ uIoo x p.c := Eq.mpr hc hcx
  have hm := (open_mass p hx hcx).le
  constructor
  · have hh := (q.line_anchor φ W d B s m mesh p l hr hn h hB hrd.fit hpr hrd.good hnear
      hε hg c).trans hε'
    have h₀ := ht _ (h₁.trans hj') (q.trialCourse φ W d B s m mesh p l hr hn c) rfl
      (hp.typical he c hc' hn (mesh l p.i hr))
    dsimp only at h₀
    rw [← q.trial_anchor φ W d B s m mesh p l hr hn hm] at h₀
    change |_ - (p.i.length/(d.s.β*scale l))^(1/4:ℝ)| ≤ p.i.length^(-ρ)/16 at h₀
    have hu := h₀.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hs hj' (neg_nonpos.mpr hρ.le)) (by norm_num))
    rw [p.size.length] at hu
    exact (abs_sub_le _ _ _).trans ((add_le_add hh hu).trans (by linarith only [hw']))
  have ht' : uIoo x p.c ∈ 𝓝[≠] c := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hc')
  filter_upwards [self_mem_nhdsWithin,ht'] with v hne hv
  have hv' := (open_mass p hx (uIoo_subset_uIcc _ _ hv)).le
  refine (q.end_feedback φ W d B s m mesh p l hr hn h hrd
    (hread c hm (hp c hc')) (hread v hv' (hp v hv)) hne).trans
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact (end_small s.setup.loss.pos.le h₄ (scale_mono hj) h₅ hr').trans (by linarith only [hw'])

end Critical.Trajectory.Chart

