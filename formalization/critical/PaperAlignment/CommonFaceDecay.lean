import PaperAlignment.CommonFaceTail

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance faceReferenceDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 


def RemoteControl (P : ProbabilityMeasure Ω) (U : Reference y) (hσ : 0 < σ) (hu : σ ≤ 1)
    (r C γ A c : ℝ) : Prop :=
  (∀ (n : ℝ) (p : Pair), n^2*r ≤ dist p.1 p.2 →
    ∀ w, ‖anchorEntry U hσ hu w p‖ ≤ C*Real.exp (-γ*n^2)) ∧
  ∀ (n : ℝ) (p : Quad), n^2*r ≤ diameter p →
    ‖covariance (supply P) (anchorEntry U hσ hu) p‖ ≤ A*Real.exp (-c*n^2)

theorem remote_control {U : Reference y} (hr : 0 < r) (ha : 0 ≤ A) (hc : 0 < c)
    (hp : AnchorShort U hσ hu r C γ)
    (hf : Falls (supply P) (anchorEntry U hσ hu) r A c) :
    RemoteControl P U hσ hu r C γ A c := by
  refine ⟨fun n p h w => hp w p _ h,?_⟩
  intro n p h
  refine (hf p).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha)
  rw [neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr h) hc.le

def StripDecay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (C γ A c M : ℝ) : Prop :=
  ∀ {J : ℝ} {a : Course (Space Ω) m} {x : Trajectory.Body} {i : ℕ} {t : ℝ}
    {y : Contact (Space Ω) β},
    StripChoice W φ m B M x a → Trajectory.Body.Safe β J M x → Face a t i →
    Solution a i t y → t ≤ -β*M →
    ∀ U : Reference y, RemoteControl P U hσ hu (Real.exp t) C γ A c

theorem paper_strip_decay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), m.Profiles → β ≤ 10*q.δ →
      ∀ {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1),
      ∃ C γ A c : ℝ, 0 ≤ C ∧ 0 < γ ∧ 0 ≤ A ∧ 0 < c ∧
        ∀ᶠ M in atTop, StripDecay W φ m B hσ hu C γ A c M := by
  filter_upwards [paper_anchor_covariance_tail (β := β) W φ] with B he
  intro q m d hd σ hσ hu
  obtain ⟨A,c,hA,hc,h⟩ := he q m d hd hσ hu
  obtain ⟨C,γ,hC,hγ,h'⟩ := paper_anchor_heat_tail P q.beta hσ hu
  refine ⟨C,γ,A,c,hC,hγ,hA,hc,?_⟩
  filter_upwards [h,h'] with M hf hp
  intro J a x i t y ha hx hi hy ht U
  exact remote_control (Real.exp_pos _) hA hc (hp ha hx hi hy ht U) (hf.2 ha hx hi hy ht U)

end Comparison
end Critical.Shield.Reset
