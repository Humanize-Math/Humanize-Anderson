import Critical.SpatialTotalMerge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance spatialTotalCostsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialTotalCostsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot

variable {k n : ℕ} {F C C' : ℝ} {hk : k ≤ s.grid.k} {M' : ℝ}

theorem Panel.amplify {hj : j < s.grid.k} (p : h.Panel hj z M C F)
    (hc : C ≤ C') : h.Panel hj z M C' F := by
  refine ⟨p.ticks,p.one,p.nonneg,?_⟩
  intro x l
  obtain ⟨ε,r,c,hf⟩ := p.test x l
  refine ⟨ε,r,⟨c.ne,c.hr,c.small,c.margin,c.ritz,?_⟩,hf⟩
  refine ⟨c.localize.power.mono (mul_le_mul_of_nonneg_right hc (sq_nonneg _)),?_⟩
  intro σ n hσ hn h₁ h₂ h₃ h₄
  filter_upwards [c.localize.smooth hσ hn h₁ h₂ h₃ h₄] with y hy
  exact hy.trans hc

theorem prefix_costs (φ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ)
    {γ θ η : ℝ} (hγ : 0 < γ) (hη : γ ≤ η) (ht : historyExponent m + 22 ≤ θ) (J : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w), A ≤ -w.1 →
      ∀ {k : ℕ} (hk : k ≤ s.grid.k) (hp : RateProbes s K)
      {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
        (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
      ∀ᵐ z ∂ν₀, h.frozenGood k z →
        h.PrefixControlAt hk z J (Real.exp (2*γ*A)^2) (Real.exp (-γ*A))
          (Real.exp (saving γ J*A)) (Real.exp (-θ*A)) →
        h.SensorBound π k (Real.exp (η*A)) z hp ∧ h.EnergyBound π k (Real.exp (η*A)) z := by
  have he : (PlaneCost.degree J : ℝ)*saving γ J ≤ γ := by
    have hh : 0 < (PlaneCost.degree J : ℝ) := by unfold PlaneCost.degree; positivity
    rw [saving,mul_div_cancel₀ _ hh.ne']
  filter_upwards [plane_universal (W:=W) (B:=B) φ m,
    PlaneCost.limits (W:=W) (B:=B) φ m K (saving_pos hγ J) ht] with A hc ha
  intro s w h hA k hk hp H _ _ π hπ
  have hq : 1 ≤ Real.exp (2*γ*A)^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) s.pos.le))
  obtain ⟨hl,hu⟩ := (ha h k hk).fee_le J he
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη s.pos.le)
  have hc' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hA (saving_pos hγ J).le)
  have hh := (hc h hA π hπ K hp).terminal hk hq (Real.exp_pos _).le (Real.exp_pos _).le hl
    (M:=A) (F:=Real.exp (-θ*A))
  have hd := (hc h hA π hπ K hp).ledger hk hq (Real.exp_pos _).le (Real.exp_pos _).le hl
    (((ha h k hk).ledger_cost J he).trans hm) (M:=A) (F:=Real.exp (-θ*A))
  filter_upwards [hh,hd] with z hs he hg hP
  have hp' := fun i hi => (hP.panels i hi).amplify hc'
  exact ⟨fun j hj _ x => (hs hg hP.active hp' j hj x).trans (hu.trans hm),he hg hP.active hp'⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
