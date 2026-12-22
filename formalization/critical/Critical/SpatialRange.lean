import Critical.SpatialHistory
import Critical.SpatialScarce

/-! The kernel exponent can be fixed below any prescribed positive
threshold by reducing the two weighted reconstruction rates. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}

theorem optics_at (Z : Type) [MeasurableSpace Z] (hβ : 0 < β) {c₀ : ℝ} (h₀ : 0 < c₀) :
    ∃ o : Optic Z β, o.γ ≤ c₀ := by
  have hM : 0 ≤ Method.heatCost := by unfold Method.heatCost; positivity
  obtain ⟨C,c,hC,hc,hsm⟩ := smooth
  obtain ⟨k,hk,hg⟩ := suitable
  obtain ⟨κ,hκ,_,hκ',g⟩ := Contact.weighted_green (Ω := Z) hβ hM
    (by positivity : 0 < min k c)
  have hc' : κ ≤ c := by linarith only [hκ',min_le_right k c,hκ]
  have hk' : κ ≤ k := by linarith only [hκ',min_le_left k c,hκ]
  obtain ⟨D,a,hD,ha,hq⟩ := Contact.quarter_decay (Ω := Z) hβ hM
  let γ := min c₀ a
  have hγ : 0 < γ := lt_min h₀ ha
  let η := min (κ/2) (min (γ/2) (κ/6) / (2*Real.pi))
  have he : 0 < η := by unfold η; positivity
  have hh : η ≤ κ/2 := min_le_left _ _
  have hπ := (le_div_iff₀' (by positivity : 0 < 2*Real.pi)).mp
    (show η ≤ min (γ/2) (κ/6) / (2*Real.pi) from min_le_right _ _)
  obtain ⟨B,hB,hb⟩ := slot_W (Z := Z) (δ := β) hγ he (hπ.trans (min_le_left _ _)) hκ
    (by linarith only [hπ,min_le_right (γ/2) (κ/6)] : κ/6 + 2*Real.pi*η ≤ κ/3)
  obtain ⟨ξ,hi,hξ,hξ',g'⟩ := Contact.weighted_green (Ω := Z) hβ hM
    (by positivity : 0 < min η c)
  obtain ⟨E,hE,h₁⟩ := W_window hκ
  obtain ⟨F,hF,h₂⟩ := W_window hi
  refine ⟨⟨κ,η,ξ,γ,C,D+1,B,E,F,hκ,he,hi,hγ,hC,by linarith,hB,hE,hF,hh,
    by linarith only [hξ,min_le_left η c,he],?_,?_,?_,?_,?_,?_,?_⟩, min_le_left _ _⟩
  · intro s d hs hd hu
    exact hsm hs.pos hs.unit hs.pi hd (hu.trans (max_le hc'
      (by linarith only [hξ',min_le_right η c,hi])))
  · intro s d hs hd hu
    exact hg hs.pos hd.le (hu.trans hk')
  · intro s hs G hG y z ha hS hp
    exact ⟨g hs.pos hs.unit hs.pi hG y z ha hS hp,g' hs.pos hs.unit hs.pi hG y z ha hS hp⟩
  · intro s hs G hG y z ha hS hp x u v
    refine (hq hs.pos hs.unit hs.pi hG y z ha hS hp u v).trans ?_
    have hs' := hs.pos
    refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    rw [neg_mul,sub_eq_add_neg]
    exact (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))).trans
      (le_add_of_nonneg_left (by positivity))
  · intro s d hs hd
    exact hb hs.pos hs.unit hd
  · intro s b T hs
    exact h₁ hs.pos hs.unit
  · intro s b T hs
    exact h₂ hs.pos hs.unit

end Critical.Shield.Spatial
