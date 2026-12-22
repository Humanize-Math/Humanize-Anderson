import Critical.ShortCubicUniform
import Critical.ClockProfileMeasured
import Critical.LoopDet

/-! The survey of the scalar variance gives the upper and lower bounds
needed for every as-yet unnormalised kinetic projection, simultaneously
over all cutoffs whose lengths lie between the two adjacent scales. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))



open TwoLoop.Physical
local notation "K₀" => (|rates.L| *(2*Real.pi)^2)

theorem running_bounds {C N L b y K : ℝ} (hn : 0 < N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hc : 8 ≤ C) (hk : 2*K ≤ C) (hy : 1/2 ≤ y) (hy' : y ≤ 2)
    (hb : (1/2)/L ≤ b) (hb' : b ≤ K/L) :
    0 < b/y ∧ b/y ≤ C/N ∧ 1/(b/y) ≤ C*N := by
  have hp := hn.trans_le hl
  have he : 0 < y := by linarith only [hy]
  have h₀ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hc' : 0 < C := by linarith only [hc]
  refine ⟨div_pos h₀ he,?_,?_⟩
  · rw [div_le_div_iff₀ he hn]
    linarith only [(le_div_iff₀ hp).mp hb',hk,mul_le_mul_of_nonneg_left hl h₀.le,
      mul_le_mul_of_nonneg_left hy hc'.le]
  · rw [one_div,inv_div,div_le_iff₀ h₀]
    linarith only [hy',(div_le_iff₀ hp).mp hb,mul_le_mul_of_nonneg_left hu h₀.le,
      mul_le_mul_of_nonneg_right hc (mul_pos hn h₀).le]

theorem SurveyRange.regularity (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N → b.Trusted →
      AdmissibleRecord W φ q m L B J b.p → ∀ r : b.Retained,
      ∀ {C : ℝ} {G : KineticMatrix}, 8 ≤ C → 2*K₀ ≤ C → matrixCube G (1/32) →
      Regularity r G C N := by
  obtain ⟨_,_,hh⟩ := h.cubic_budget hb d
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop N₀,eventually_gt_atTop (0:ℝ)] with N hN hn
  intro b hl hu ht hv r C G hc hk hG
  have ho := hv.origin
  obtain ⟨_,hs⟩ := h₀ _ (hN.trans hl) b rfl ht hv r
  constructor
  · intro j hj
    obtain ⟨Q,hQ,hk,ha⟩ := ho.reference j
    have hr : (b.p.pre j).ref.D = b.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
    have hm := ho.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos ho.start.hl ho.start.hb b.p.i).le
    exact ⟨ho.regular,hj,hr,⟨_,hpos,hm⟩,fun _ hs => r.field_symm ho hj hs⟩
  · intro j hj t he
    have ht := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
    exact running_bounds (y := Real.sqrt G.det) hn hl hu hc hk (by linarith only [ht])
      (by linarith only [ht]) (hs j hj t he).1 (hs j hj t he).2

end Critical.Shield.Method
