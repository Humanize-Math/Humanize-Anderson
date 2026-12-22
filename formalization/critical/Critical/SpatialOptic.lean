import Critical.SpatialAdjacent
import Critical.SpatialRare

/-! Fixed choices for the weighted resolvent and heat estimates.
The inner estimate uses a slower exponential weight to retain the
spatial dependence in the reconstructed field. -/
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

structure Small (s : ℝ) : Prop where
  pos : 0 < s
  unit : s ≤ 1
  pi : 2*Real.pi*s ≤ 1

theorem Small.shrink (h : Small s) (ht : 0 < t) (hu : t ≤ s) : Small t :=
  ⟨ht,hu.trans h.unit, (mul_le_mul_of_nonneg_left hu (by positivity)).trans h.pi⟩

structure Optic (Z : Type) [MeasurableSpace Z] (β : ℝ) where
  κ : ℝ
  η : ℝ
  ξ : ℝ
  γ : ℝ
  C : ℝ
  D : ℝ
  B : ℝ
  E : ℝ
  F : ℝ
  hk : 0 < κ
  he : 0 < η
  hi : 0 < ξ
  hγ : 0 < γ
  hc : 0 ≤ C
  hd : 1 ≤ D
  hB : 0 ≤ B
  hE : 0 ≤ E
  hF : 0 ≤ F
  half : η ≤ κ/2
  slow : 2*Real.pi*ξ ≤ 2*η/3
  smooth : ∀ {s d}, Small s → 0 < d → d ≤ max κ ξ → Smooth s d C
  masks : ∀ {s d}, Small s → 0 < d → d ≤ κ → Suitable s d
  green : ∀ {s}, Small s → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
    (y : Contact Z β) (z : Z), y.a = matrixHeat G hG → y.S = s^2 →
    Prepared (y.b.V z) s Method.heatCost → y.WeightedGreen s κ z ∧ y.WeightedGreen s ξ z
  large : ∀ {s}, Small s → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
    (y : Contact Z β) (z : Z), y.a = matrixHeat G hG → y.S = s^2 →
    Prepared (y.b.V z) s Method.heatCost → ∀ x, LocalSlot y z s (κ/6) γ D x
  charge : ∀ {s d}, Small s → 0 ≤ d → ∀ (y : Contact Z β) (z : Z) (x : UnitTorus),
    LocalSlot y z s (κ/6) γ d x → ∀ u, W x s κ (slot y z u) ≤ B*d*W x s η u
  windowK : ∀ {s b T}, Small s → b*s ≤ κ/3 → 0 ≤ T → ∀ x : UnitTorus, ∀ u : UnitTorusL2,
    (∀ᵐ y ∂ν, window b x y * ‖u y‖ ≤ T) → W x s κ u ≤ E*s^2*T
  windowI : ∀ {s b T}, Small s → b*s ≤ ξ/3 → 0 ≤ T → ∀ x : UnitTorus, ∀ u : UnitTorusL2,
    (∀ᵐ y ∂ν, window b x y * ‖u y‖ ≤ T) → W x s ξ u ≤ F*s^2*T

theorem optics (Z : Type) [MeasurableSpace Z] (hβ : 0 < β) : Nonempty (Optic Z β) := by
  have hM : 0 ≤ Method.heatCost := by unfold Method.heatCost; positivity
  obtain ⟨C,c,hC,hc,hsm⟩ := smooth
  obtain ⟨k,hk,hg⟩ := suitable
  obtain ⟨κ,hκ,_,hκ',g⟩ := Contact.weighted_green (Ω := Z) hβ hM
    (by positivity : 0 < min k c)
  have hc' : κ ≤ c := by linarith only [hκ',min_le_right k c,hκ]
  have hk' : κ ≤ k := by linarith only [hκ',min_le_left k c,hκ]
  obtain ⟨D,γ,hD,hγ,hq⟩ := Contact.quarter_decay (Ω := Z) hβ hM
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
  refine ⟨κ,η,ξ,γ,C,D+1,B,E,F,hκ,he,hi,hγ,hC,by linarith,hB,hE,hF,hh,
    by linarith only [hξ,min_le_left η c,he],?_,?_,?_,?_,?_,?_,?_⟩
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
    exact le_add_of_nonneg_left (by positivity)
  · intro s d hs hd
    exact hb hs.pos hs.unit hd
  · intro s b T hs
    exact h₁ hs.pos hs.unit
  · intro s b T hs
    exact h₂ hs.pos hs.unit

end Critical.Shield.Spatial
