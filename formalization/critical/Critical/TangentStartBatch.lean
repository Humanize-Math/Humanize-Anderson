import Critical.TangentStartZonesReady

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartBatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartBatchTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)






variable {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {T : Ω → Op}
  {α ℓ : ℝ}
open Shield.Alarm Residual.Touch


open Modulation


variable {F : Ω → Op} {x x' : UnitTorus}

theorem Regular.relax (h : Regular y B) (h₁ : B ≤ C) : Regular y C :=
  ⟨h.big.trans h₁,fun x => (h.input x).trans h₁,fun x => (h.free x).trans h₁,
    fun x z => (h.actual x z).trans h₁,h.lower.trans h₁⟩

theorem standard_limit (B : ℝ) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {D : ℝ}, C ≤ D →
    ∀ {i : Cutoff} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {γ ℓ : ℝ},
    1 ≤ i.length → 16416 ≤ Real.exp i.length → i.ε * (2*(φ.radius+3)) < 1 →
    0 < γ → γ*Real.sqrt i.length ≤ 16 → y.S ≤ 1 → y.S/i.ε^2 ≤ ℓ → Regular y B →
    Source P E y (freeNoise φ W i γ) D γ ℓ γ := by
  obtain ⟨U,hU,hu⟩ := peak_moment φ W (show 0 < 512 by decide)
  refine ⟨max B (max U (max (sampleCost φ*B) (32*heatCap^2))),le_max_left _ _,?_⟩
  intro D hd i E δ y γ ℓ hl he hi hg hg' hy hh hr
  have he' := i.positive
  obtain ⟨-,h₁,h₂⟩ := (show B ≤ D ∧ U ≤ D ∧ max (sampleCost φ*B) (32*heatCap^2) ≤ D by
    simpa only [max_le_iff] using hd)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hm : i.ε*φ.radius < 1/2 := by linarith only [hi,he']
  refine standard_source φ W i hm hg hy hh hr h₃ h₄ ?_
  have hp := hu hl he hi y.positive hg hg'
  rw [Nat.cast_ofNat] at hp
  exact hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul h₁ hh
    (div_nonneg y.positive.le (sq_nonneg _)) (hU.le.trans h₁)))

variable {φ}

theorem source_limit (d : JetSplit φ) (B : ℝ) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {i : Cutoff} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {γ ℓ t : ℝ},
    1 ≤ i.length → 16416 ≤ Real.exp i.length → i.ε * (2*(φ.radius+6)) < 1 →
    0 < γ → γ*Real.sqrt i.length ≤ 16 → y.S ≤ 1 → y.S/i.ε^2 ≤ ℓ → Regular y B →
    0 < t → i.ε^2/y.S ≤ 4/t^2 →
    Source P E y (freeNoise φ W i γ) C γ ℓ γ ∧
    Source P E y (logSource W i d γ) C γ ℓ (γ/t^2) := by
  obtain ⟨U,hU,hu⟩ := standard_limit φ W B
  obtain ⟨V,-,hv⟩ := standard_limit d.up W B
  obtain ⟨Q,-,hq⟩ := standard_limit d.down W B
  let D := max V Q
  let C := max U (max ((d.a+d.b)*D) (128*heatCap^2*logCost d))
  refine ⟨C,hU.trans (le_max_left _ _),?_⟩
  intro i E δ y γ ℓ t hl he hi hg hg' hy hh hr ht hs
  have h := i.positive
  have h' := y.positive
  refine ⟨hu (le_max_left _ _) hl he (by linarith only [h,hi]) hg hg' hy hh hr,
    log_source W i d hg hy (le_trans (by positivity) hh) ht hs
      (hv (le_max_left _ _) hl he ?_ hg hg' hy hh hr)
      (hq (le_max_right _ _) hl he ?_ hg hg' hy hh hr)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  · rw [d.radius];linarith only [hi]
  · rw [d.radius'];linarith only [hi]
end Critical.Trajectory.FirstContact.Outer.Start
