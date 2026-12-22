import PaperAlignment.CommonFacePath

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance faceReferenceTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

def MeasuredCovarianceTail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (C c M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧
  ∀ {J : ℝ} {a : Course (Space Ω) m} {x : Trajectory.Body} {i : ℕ} {t : ℝ}
    {y : Contact (Space Ω) β},
    StripChoice W φ m B M x a → Trajectory.Body.Safe β J M x → Face a t i →
    Solution a i t y → t ≤ -β*M →
    ∀ U : Reference y, Falls (supply P) (anchorEntry U hσ hu) (Real.exp t) C c

theorem paper_anchor_covariance_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), m.Profiles → β ≤ 10*q.δ →
      ∀ {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1),
      ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ M in atTop, MeasuredCovarianceTail W φ m B hσ hu C c M := by
  filter_upwards [Gauge.exists_large (β := β) W φ] with B he
  intro q m d hd σ hσ hu
  obtain ⟨C,c,hC,hc,h⟩ := anchored_fall W φ m B d hσ hu
  obtain ⟨D,γ,_,_,hd'⟩ := paper_anchor_heat_tail P q.beta hσ hu
  have hh : ∀ᶠ M in atTop, MeasuredTails W φ m B hσ hu C c D M := by
    filter_upwards [he q m hd,h,hd'] with M hg hf hm
    refine ⟨hg,hf,?_⟩
    intro s J x i t y hx hi hy ht U
    have hs : StripChoice W φ m B M x (s.sample x) := .inl ⟨s,rfl⟩
    exact AnchorShort.bound (r := Real.exp t) (γ := γ) (hm hs hx hi hy ht U)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [eventually_ge_atTop (N+1),hh] with M hm hk
  refine ⟨hk.1,?_⟩
  intro J a x i t y hs hx hi hy ht
  rcases hs with ⟨s,rfl⟩|⟨L,s,he,rfl⟩
  · exact hk.2.1 s hx hi hy
  have hl : N ≤ L := by linarith only [hm,he,Nat.floor_le s.pos.le]
  exact rolling_anchor_tails s he (fun l h => hN l (hl.trans h)) hx ht hi hy

#print axioms paper_anchor_covariance_tail

end Comparison
end Critical.Shield.Reset
