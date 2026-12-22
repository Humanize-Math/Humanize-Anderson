import Critical.SpatialTotalStable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalMergeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {θ : ℝ}


open Shot Alarm.OffBall
variable {Y : ℝ} (a : s.Account Y) {b : ℕ → Input} (g : ∀ i, s.Room (b i))
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {k n : ℕ} {F γ ε : ℝ}

theorem Panel.raise {h : s.Room w} {hj : j < s.grid.k} (p : h.Panel hj z M C F)
    {C' : ℝ} (hh : A ≤ M) (hc : C ≤ C') :
    h.Panel hj z A C' F := by
  refine ⟨Nat.floor_le s.pos.le,p.one,p.nonneg,?_⟩
  intro x l
  obtain ⟨ε,r,c,hf⟩ := p.test x l
  refine ⟨ε,r,⟨c.ne,c.hr,c.small,c.margin,c.ritz,?_⟩,hf⟩
  refine ⟨c.localize.power.mono (mul_le_mul_of_nonneg_right hc (sq_nonneg _)),?_⟩
  intro σ n hσ hn h₁ h₂ h₃ h₄
  filter_upwards [c.localize.smooth hσ hn h₁ (h₂.trans hh) h₃ h₄] with y hy
  exact hy.trans hc

/-- Two nested windows fix a common separation threshold along the limiting sequence. -/
theorem merge_prefix (hk : k ≤ s.grid.k) (ha : 2 ≤ A) (hl : A ≤ -w.1)
    (hγ : 0 < γ) (he : 0 < ε)
    (hs : h.ActivePrefix z k n (Real.exp (2*γ*(-w.1))^2) (Real.exp (-(2*γ)*A)))
    (hs' : h.ActivePrefix z k n (Real.exp (γ*(-w.1))^2) (Real.exp (-γ*A)))
    (hp : ∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z (-w.1)
      (Real.exp (ε/2*(-w.1))) F) :
    h.PrefixControlAt hk z n (Real.exp (2*γ*A)^2) (Real.exp (-γ*A)) (Real.exp (ε*A)) F := by
  have ht : -w.1 ≤ 2*A := by linarith only [h.hi,ha]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj x
    obtain ⟨t,h₁,h₂⟩ := hs.1 j hj x
    refine ⟨t,h₁,?_⟩
    intro i hi hu
    apply h₂ i hi
    refine hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _) _) (s.grid.pos _).le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))
  · intro j hj i hi hu
    refine hs'.2 j hj i hi (lt_of_le_of_lt ?_ hu)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr ?_) _) (s.grid.pos _).le
    exact (mul_le_mul_of_nonneg_left ht hγ.le).trans_eq (by ring)
  · intro j hj
    exact (hp j hj).raise hl (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left ht (half_pos he).le).trans_eq (by ring)))

end Room
end Gauge
end Critical.Shield.Method.Vary
