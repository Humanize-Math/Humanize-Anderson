import PaperAlignment.PrefixThreshold
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The spatial supremum in T:prefix (ii) in the delivered smoothing
convention t = r²/16. Both spatial variables range continuously. -/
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

def WindowTail (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (j : ℕ) (x U c : ℝ) : Prop :=
  ∀ (o : UnitTorus) (z : ℝ), z ∈ Icc (paperThreshold a.i) U →
    (supply P).real {ω | z < physicalRoughKernelSupremum (Force.peeling x)
      (Real.exp x) (courseField a j x ω) o} ≤ Real.exp (-(c*a.i.length*z^2))

theorem window_bound {U : ℝ} (hU : 1 ≤ U)
    (hp : PeelControl W φ q m L B J rates e) (hf : e.f = 1) (hz : e.z = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        LowOrders a P j x g rates ∧ WindowTail P a j x U c := by
  obtain ⟨A,b,hA,hb,h⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨D,d,hD,hd,h'⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE zero_lt_one e.rate
  have hc := e.rate
  have hU₀ := zero_lt_one.trans_le hU
  refine ⟨(e.c/2)/U^2,by positivity,?_⟩
  filter_upwards [h,h',hg,hp K hK,eventually_ge_atTop (10:ℝ),
    (tendsto_roughThreshold_atTop_zero 1 4).eventually (gt_mem_nhds zero_lt_one)]
      with N hm hm' hn he hN hsmall a ha hr g cost j hj x hx hcap hpr
  obtain ⟨lo,pt⟩ := he a ha hr j hj x hx hcap hpr
  obtain ⟨hu,_,hk⟩ := hm ha hr hj hx
  have h₀ := hk (Force.peeling x) (by unfold radiusTime; ring)
  have h₁ := (hm' ha hr hj hx).2.2 (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
  have hw := Real.exp_pos x
  have hmo (z : Space Ω) := hs x hu hd _ (h₁ z)
  rw [PeelPoints,ha,hf,hz] at pt
  have ht := hn hw hu (Force.peeling x) le_rfl h₀ hmo pt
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