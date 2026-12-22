import Critical.AlarmDiagonalTail
import Critical.AlarmMassState
import Critical.AlarmTransportShift

/-! A localized dual vector for a heat sample of the screened column.
The summability estimate is uniform over all cell partitions of the
observation scale. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance colSamplingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}

structure Located (f : UnitTorusL2) (x : UnitTorus) (w C γ : ℝ) : Prop where
  scale : 0 < w
  unit : w ≤ 1
  bound : 0 ≤ C
  rate : 0 < γ
  size : ‖f‖ ≤ C*w⁻¹^4
  approx : ∀ R : ℝ, 0 ≤ R → Close f x (R*w) (C*w⁻¹^4*Real.exp (-(γ*R)))

def sampleDual (hw : 0 < w) (hG : matrixCube G (1/8)) (x : UnitTorus) :=
  Alarm.diagonal (matrixHeat G hG) (matrixKinetic G hG) (w^2)
    (physicalHeatDomain (show 0 < w^2/8 by positivity) x)

theorem sample_cost :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (x : UnitTorus),
        Located (sampleDual hw hG x) x w C γ := by
  obtain ⟨C,γ,hc,hγ,h⟩ := diagonal_tail (show (0:ℝ) < 1/8 by norm_num) (1/8)
  refine ⟨C,γ,hc,hγ,?_⟩
  intro w hw hu hπ G hG x
  have ht := h hw hu hπ (show 0 < w^2/8 by positivity) (by linarith) (by linarith)
    (by linarith only [pow_le_one₀ hw.le hu (n := 2)]) hG x
  exact ⟨hw,hu,hc.le,hγ,ht.1,ht.2⟩

theorem sample_formula (hw : 0 < w)
    (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ) (x : UnitTorus) :
    unitHeat (show 0 < w^2/8 by positivity) (p.effective unitVector) x =
      ⟪sampleDual hw hG x,p.state unitVector-unitVector⟫_ℂ := by
  have h := p.formula (Stay.wave 0) (physicalHeatDomain (show 0 < w^2/8 by positivity) x)
  rw [← p.symm_eff] at h
  have hh := congrArg (starRingEnd ℂ) h
  rw [inner_conj_symm,inner_conj_symm] at hh
  exact hh

def sampleCost (C γ : ℝ) := C*Real.exp (2*γ)*packing (γ/2)

theorem sampleCost_nonneg (hc : 0 ≤ C) (γ : ℝ) : 0 ≤ sampleCost C γ :=
  mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (tsum_nonneg fun _ => by unfold shell; positivity)

theorem slice_pair (b : Cover w) (u v : UnitTorusL2) :
    ‖⟪u,v⟫_ℂ‖ ≤ ∑ i, ‖slice b i u‖*‖slice b i v‖ := by
  have he : ⟪u,v⟫_ℂ = ∑ i, ⟪slice b i u,slice b i v⟫_ℂ := by
    simp_rw [slice_inner,← sum_inner,slice_sum]
  rw [he]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_inner_le_norm _ _)

namespace Located

variable (h : Located f x w C γ) (b : Cover w)
include h

theorem cell (i : Fin b.n) :
    ‖slice b i f‖ ≤ C*w⁻¹^4*Real.exp (2*γ) * Real.exp (-γ*(dist x (b.center i)/w)) := by
  let d := dist x (b.center i)/w
  have hw := h.scale
  have he := h.rate
  have hc := h.bound
  rw [mul_assoc,← Real.exp_add]
  by_cases hd : 2 ≤ d
  · obtain ⟨g,hg,_,ht⟩ := h.approx (d-2) (sub_nonneg.mpr hd)
    have hz : slice b i g = 0 := by
      apply Lp.ext
      filter_upwards [slice_ae b i g,hg,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with z hz h' h₀
      rw [hz,h₀,Pi.zero_apply]
      by_cases hh : z ∈ b.label ⁻¹' ({i} : Set (Fin b.n))
      · rw [indicator_of_mem hh]
        apply h'
        intro hu
        change dist z x ≤ (d-2)*w at hu
        have h₁ : d*w = dist x (b.center i) := div_mul_cancel₀ _ hw.ne'
        linarith only [hw,hu,h₁,site_radius b i hh,dist_triangle x z (b.center i),dist_comm z x]
      · rw [indicator_of_not_mem hh]
    have hh := slice_norm b i (f-g)
    rw [slice_sub,hz,sub_zero] at hh
    exact (hh.trans ht).trans_eq (by unfold d; ring_nf)
  · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hd) he.le
    exact ((slice_norm b i _).trans h.size).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (by unfold d at hh; linarith only [hh])))

theorem weighted (hM : 0 ≤ M) (g : Fin b.n → ℝ)
    (hg : ∀ i, g i ≤ w^2*M*Real.exp (γ/2*(dist x (b.center i)/w))) :
    (∑ i, ‖slice b i f‖ * g i) ≤ sampleCost C γ*M/w^2 := by
  have hw := h.scale
  have hc := h.bound
  let D := C*w⁻¹^4*Real.exp (2*γ)*(w^2*M)
  have he (i : Fin b.n) : ‖slice b i f‖ * g i ≤ D*Real.exp (-(γ/2)*(dist x (b.center i)/w)) := by
    refine (mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (h.cell b i) (by positivity)).trans_eq ?_)
    rw [mul_mul_mul_comm,← Real.exp_add]
    unfold D
    ring_nf
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [← Finset.mul_sum] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (decay_sum b hw h.unit (half_pos h.rate) x)
    (by unfold D; positivity)).trans_eq ?_)
  unfold D sampleCost
  field_simp
  ring

theorem bounded (hM : 0 ≤ M) (g : Fin b.n → ℝ) (hg : ∀ i, g i ≤ w^2*M) :
    (∑ i, ‖slice b i f‖ * g i) ≤ sampleCost C γ*M/w^2 := by
  have hw := h.scale
  have hγ := h.rate
  refine h.weighted b hM g fun i => (hg i).trans (le_mul_of_one_le_right
    (by positivity) (Real.one_le_exp_iff.mpr ?_))
  exact mul_nonneg (half_pos hγ).le (div_nonneg dist_nonneg hw.le)

theorem inner (hM : 0 ≤ M) (u : UnitTorusL2) (hu : ∀ i, ‖slice b i u‖ ≤ w^2*M) :
    ‖⟪f,u⟫_ℂ‖ ≤ sampleCost C γ*M/w^2 :=
  (slice_pair b f u).trans (h.bounded b hM _ hu)

end Located

end Critical.Shield.Alarm.Mass
