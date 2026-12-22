import PaperAlignment.PrefixGaussian
import PaperAlignment.PrefixThreshold
import PaperAlignment.PrefixLink

/-! The continuous two-end window for any fixed positive smoothing
fraction up to 1/16. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open OffBall.Source Method.Vary Mass.Force Scan Contact.HeatBudget
open scoped ENNReal

variable {σ : ℝ}

theorem thermal_modulus {A : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (hσ' : σ ≤ 1/16) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : ℝ), Real.exp x ≤ 1 →
    let ht := mul_pos hσ (sq_pos_of_pos (Real.exp_pos x))
    ∀ {b : ℝ}, 0 < b → ∀ V, KernelCost (half_pos ht) (Real.exp x) A b V →
      Smooth ht (Real.exp x) D V := by
  obtain ⟨C,hC,hHeat⟩ := exists_integral_abs_unitTorusHeat_firstDifference_le (half_pos hσ)
  refine ⟨A*C,by positivity,?_⟩
  intro x hw ht b hb V hk u v u' v' hu hv Q
  let w := Real.exp x
  have hw' : 0 < w := Real.exp_pos x
  have hs : 0 < σ/2*w^2 := by positivity
  have he : σ/2*w^2 = σ*(Real.exp x)^2/2 := by unfold w; ring
  have h₀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (he : s = t) :
      physicalHeatSmoothedKernel hs V = physicalHeatSmoothedKernel ht V := by subst t; rfl
  have hbase (u v) : ‖physicalHeatSmoothedKernel hs V (u,v)‖ ≤ A/w^6 := by
    rw [h₀ _ _ hs _ he,le_div_iff₀ (by positivity),mul_comm]
    exact (hk u v).trans (mul_le_of_le_one_right hA (edge_le_one hb hw' _ _))
  have hl := norm_physicalHeatSmoothedKernel_sub_le_L1_probes hs hs V u v u' v'
    (by positivity) hbase
  rw [h₀ _ _ (add_pos hs hs) ht (by rw [he]; ring)] at hl
  letI : Fact (0 < (1:ℝ)/w) := ⟨by positivity⟩
  have hL : 2*Real.sqrt (4*(σ/2)) ≤ 1/w := by
    refine le_trans ?_ ((le_div_iff₀ hw').mpr (by rw [one_mul]; exact hw) : (1:ℝ) ≤ 1/w)
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ)/2 ∧ 4*(σ/2) ≤ (1/2:ℝ)^2 by
      constructor <;> linarith)
    linarith only [h]
  have hUL := add_le_add (hHeat hw' hL u u' hu) (hHeat hw' hL v v' hv)
  refine (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hUL
    (by positivity))) (by positivity : 0 ≤ w^6)).trans_eq ?_
  change w^6*(A/w^6*(C*(dist u u'/w)+C*(dist v v'/w))) = A*C*(dist u u'/w+dist v v'/w)
  field_simp
  ring

def HeatTail (hσ : 0 < σ) (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (j : ℕ) (x U c : ℝ) : Prop :=
  ∀ (o : UnitTorus) (z : ℝ), z ∈ Icc (paperThreshold a.i) U →
    (supply P).real {ω | z < physicalRoughKernelSupremum (mul_pos hσ (sq_pos_of_pos (Real.exp_pos x)))
      (Real.exp x) (courseField a j x ω) o} ≤ Real.exp (-(c*a.i.length*z^2))

theorem thermal_window (hσ : 0 < σ) (hu' : σ ≤ 1/16) {U : ℝ} (hU : 1 ≤ U)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : m.Profiles) (hv : MovingProbes m) :
    ∃ f : ℝ, 0 < f ∧ ∀ {rates : Contact.Rates} {e : TailRange},
      PeelControl W φ q m L B J rates e → e.f = f → e.z ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        LowOrders a P j x g rates ∧ HeatTail hσ P a j x U c := by
  obtain ⟨f,hf,hl⟩ := PointCut.heat_link hσ hu' W φ m L B J hm hv
  refine ⟨f,hf,?_⟩
  intro rates e hp hef hez
  obtain ⟨H,hH,hh⟩ := hl hp hef hez
  obtain ⟨c,hc,hp'⟩ := Arc.band_points hH
  obtain ⟨A,b,hA,hb,h⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    hσ (by linarith)
  obtain ⟨D,d,hD,hd,h'⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (half_pos hσ) (by linarith)
  obtain ⟨E,hE,hs⟩ := thermal_modulus hD hσ hu'
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE zero_lt_one hc
  have hU₀ := zero_lt_one.trans_le hU
  refine ⟨(c/2)/U^2,by positivity,?_⟩
  filter_upwards [h,h',hg,hp K hK,hh,hp',eventually_ge_atTop (10:ℝ),
    (tendsto_roughThreshold_atTop_zero 1 4).eventually (gt_mem_nhds zero_lt_one)]
      with N hm hm' hn he ho' hpt hN hsmall a ha hr g cost j hj x hx hcap hpr
  obtain ⟨lo,_⟩ := he a ha hr j hj x hx hcap hpr
  obtain ⟨hu,hm₀,hk⟩ := hm ha hr hj hx
  have hw := Real.exp_pos x
  have ht₀ := mul_pos hσ (sq_pos_of_pos hw)
  have h₀ := hk ht₀ rfl
  have h₁ := (hm' ha hr hj hx).2.2 (half_pos ht₀) (by ring)
  have hmo (z : Space Ω) := hs x hu hd _ (h₁ z)
  have pt := hpt ht₀ hw hm₀ (ho' ha hr j hj x hx hcap hpr) K
  have ht := hn hw hu ht₀ le_rfl h₀ hmo pt
  refine ⟨lo,fun o z ho => ?_⟩
  have ht' := threshold_le hr (hN.trans_eq ha.symm)
  rw [ha] at ht'
  have hn' : 0 < N := by linarith
  have hv := enlarge_tail hw hn' (half_pos hc)
    (show 0 ≤ roughThreshold 1 N 4 by unfold roughThreshold; positivity)
    hsmall.le ht hU o (ht'.trans ho.1) ho.2
  rw [ha]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hv

end Critical.Shield.Alarm.Selection
