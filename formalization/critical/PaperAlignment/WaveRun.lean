import PaperAlignment.WaveTree
import PaperAlignment.WaveVisit

/-! Select the retained tree with last observation at R=d². -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance waveTreeRunFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical TwoLoop.Physical.Character





open TwoLoop.Quadrature
variable {C D ω : ℝ}

def DeepTrees (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Trajectory.Rules)
    (rates : Contact.Rates) : Prop :=
  ∀ (s : Gauge W φ m B N) {x : State},
    Trajectory.Body.Safe β J N x → Through (s.sample x) P (-β*N) R →
    ∃ a : s.TreeData x r.K N r.δ, a.Aligned (-β*N) rates J ∧ a.finish = -2*β*N

theorem deep_clearance (hb : 0 < β) :
    ∀ᶠ N in atTop, 20*Real.log N ≤ β*N/2 := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < β/40 by positivity),
    eventually_ge_atTop (1:ℝ)] with N h hn
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn),
    abs_of_pos (zero_lt_one.trans_le hn)] at h
  linarith

theorem DeepTreeEnvelope.timed (h : DeepTreeEnvelope W φ m B J N C ω rates)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (hn : 1024 ≤ N)
    (hlog : 20*Real.log N ≤ β*N/2)
    (hω : 0 < ω) (hω' : ω ≤ 1)
    (hc : 256 ≤ C) (hcap : capAmount rates φ β J ≤ C/2*ω)
    (hk : 2*(|rates.L| *(2*Real.pi)^2) ≤ C)
    (hD : 2*q.setup.loss.K+1 ≤ D)
    (a : Trajectory.Rules) (hd : a.δ ≤ ω/512)
    (hf : TrimBudget κ C D N a.K a.δ)
    (hg : Gain W φ m B J R (rates.height φ β J) N a) :
    DeepTrees W φ m B J R N a rates := by
  intro s x hx ht
  have hN : 0 < N := by linarith
  have hi := hg.inward s le_rfl hx
  obtain ⟨v,r,he,hy,h₀,h₁,hk'⟩ := cap_visit hb hβ hn hlog hx hi ht
  have hl : N ≤ N := le_rfl
  have hu : N ≤ 2*N := by linarith
  have hv := time_record hx hi ht he hy
  have hm' := h.bound (M := 300*β*N) s x hl hu hx v r he hv (by linarith only [h₁])
  have hG : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hn,hl]))))
  have hj : 0 < Real.sqrt (Trajectory.Body.G x).det := by
    linarith only [abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)]
  have hn' : (r.k:ℝ)+1 ≤ D*N := by
    linarith only [hk',mul_le_mul_of_nonneg_right hD (by linarith only [hn] : 0 ≤ N),
      mul_le_mul_of_nonneg_left hu q.setup.loss.pos.le,hn]
  obtain ⟨p,hp₀,hp₁,hp₂,hstart,hstop,hgap,hend⟩ := hf.at_doubled_cap hj
    (Trajectory.Body.cube x hx.matrix) hω hd q.beta hβ hlog h₀ h₁ hn'
  have hs : TreeSources p := by
    refine ⟨hp₁.le.trans h₁,hgap,?_⟩
    rw [hp₀,hp₁,hp₂]
    rw [show -(3/2)*β*N = -(300*β*N)/200 by ring]
    exact hm'
  exact ⟨⟨v,he,r,C,D,p,hs,hp₂.le.trans hω',hstart,hstop⟩,
    ⟨hy,by change _ ≤ C/2*p.ω; rwa [hp₂],hc,hk⟩,hend⟩

theorem DeepTreeControl.produce (h : DeepTreeControl W φ m B J rates)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) :
    ∃ K₀ δ₀ : ℝ, 0 < δ₀ ∧ ∀ a : Trajectory.Rules, K₀ ≤ a.K → a.δ ≤ δ₀ →
      ∀ R : ℝ, (∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N a) →
        ∀ᶠ N in atTop, DeepTrees W φ m B J R N a rates := by
  obtain ⟨C,ω,hω,hω',hc,hcap,hk,h⟩ := h
  let D := max (max C (C*TwoLoop.Profile.allowance κ C))
    (max (2*q.setup.loss.K+1) (16*κ))
  have hD₁ : C ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD₂ : C*TwoLoop.Profile.allowance κ C ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD₃ : 2*q.setup.loss.K+1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₄ : 16*κ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max D (max (9*D/(4*κ)) ((2*D+9*D^2+60*D^3)/(2*κ))),ω/512,
    by positivity,?_⟩
  intro a ha hd R hg
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ha
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hp := κ_pos
  rw [div_le_iff₀ (by positivity),mul_comm a.K] at h₃ h₄
  have hf := eventual_budget hp (by linarith only [hc] : 1 ≤ C) hD₁ hD₂ hD₄ h₁ h₃ h₄ a.power
    (by linarith only [hd,hω'])
  filter_upwards [h,hg,hf,deep_clearance q.beta,eventually_ge_atTop (1024:ℝ)] with N hN hv hbudget hl hn
  exact hN.timed hb hβ hn hl hω hω' hc hcap hk hD₃ a hd hbudget hv

end Gauge
end Critical.Shield.Method.Vary
