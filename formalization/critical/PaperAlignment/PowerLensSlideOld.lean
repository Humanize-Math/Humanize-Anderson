import PaperAlignment.PowerLensSlideSeeds

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactPanelOld : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal
variable {r κ D : ℝ} {a v o : ℕ}


variable [HeatRatio]
variable {Z : ℝ} {f : ℕ}

def SlidingLensPanel (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (g : BriefRule q hσ) (b : EarlierDrift) (Z : ℝ) (f v o : ℕ) :=
  ∀ {i k} (hi : i ≤ endIndex) (_hk : k ≤ endIndex) {y : ℝ} (_e : s.Shot y),
    rad k ≤ Real.exp y → Real.exp y ≤ rad (endIndex) →
    Real.exp y/(⌊A⌋₊:ℝ)^f ≤ rad i → rad i ≤ Real.exp y/(⌊A⌋₊:ℝ)^Z →
    ∀ (p : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
      (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
      let S := (⋃ l ∈ I, T l)
      let r := Real.exp y
      let D := stripWarmSize b.hκ (d.site hi).S r b.L (Real.exp (2*b.κ)) A (A^3)
      let Q := (A^v)⁻¹*d.mildFullMajor hσ X H k
      Bound ν₀ 128 (S.indicator (d.briefBoxProbe hσ hi X p r g.κ (briefUnit g A (f*2))))
        ((stripPulse g.hκ*g.L)^2*(radialCost (show 0 < g.κ/4 by have := g.hκ; positivity))^2*Q) ∧
      Bound ν₀ 128 (S.indicator (d.briefBoxProbe hσ hi X (p.2,p.2) (A^3*r) b.κ D))
        (stripWarmFactor b.hκ b.L (Real.exp (2*b.κ)) *
          (radialCost (show 0 < b.κ/4 by have := b.hκ; positivity))^2*Q)

theorem sliding_lens_panel
    (hc : d.SlidingLensEarlyControl hσ X H f (v+(f*2*9+42)) o)
    (hH : 0 ≤ H) (hZ : 30 ≤ Z) (g : BriefRule q hσ) (b : EarlierDrift) :
    d.SlidingLensPanel hσ X H g b Z f v o := by
  intro i k hi hk y e hl hu hal hau p ι I T hI hT S r D Q
  have ha := s.pos
  have hA : 1 ≤ A := by linarith only [s.large]
  have h₀' : 10 ≤ A := by linarith only [s.large]
  have hn : (0:ℝ) < ⌊A⌋₊ := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hr := Real.exp_pos y
  have hs : rad k ≤ A^f*rad i :=
    hl.trans (((div_le_iff₀' (by positivity : 0 < (⌊A⌋₊:ℝ)^f)).mp hal).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.floor_le ha.le) f)
        (d.fit.pos hi).le))
  have ht := ((Real.le_log_iff_exp_le (d.fit.pos le_rfl)).mpr hu).trans (d.radius_upper le_rfl)
  have hβ : y ≤ -β*A := by linarith only [ht,mul_le_mul_of_nonneg_right d.small ha.le,ha]
  have hy := contact_gap s.large hZ (d.fit.pos hi).le hau
  have hm := d.point_ratios hi e h₀' hZ hal hau
  rw [d.point_time] at hm
  have hd := strip_warm_size_bound b.hκ hA (d.site hi).positive
    (Real.exp_pos (2*b.κ)).le (by positivity : 0 ≤ A^3) le_rfl hm.2 b.L
  have hw := strip_warm_factor_nn b.hκ b.L (Real.exp_pos (2*b.κ)).le
  have hD : 0 ≤ D := by
    have := (d.site hi).positive
    unfold D stripWarmSize r
    positivity
  have hQ : 0 ≤ d.mildFullMajor hσ X H k := by
    have hl := d.fit.pos (Nat.zero_le (endIndex))
    have hk' := d.fit.pos hk
    have hh := (add_nonneg hH (mul_nonneg (Real.rpow_nonneg (div_nonneg hk'.le hl.le) _) ENNReal.toReal_nonneg)).trans (d.contact_current_height hσ hk X H)
    unfold mildFullMajor
    positivity
  refine ⟨?_,?_⟩
  · have hh := hc.box hσ hi hk hs hβ hy I T hI hT hr g.hκ (brief_unit_nn g ha.le (f*2)) p
    exact hh.mono (contact_shift (a:=f*2*7+6) hA (sq_nonneg _) hQ le_rfl (by omega))
  · have hh := hc.box hσ hi hk hs hβ hy I T hI hT (by positivity : 0 < A^3*Real.exp y)
      b.hκ hD (p.2,p.2)
    exact hh.mono (contact_shift hA hw hQ hd le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactMajorOld : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal
variable {r κ D : ℝ} {a v o : ℕ}


variable [HeatRatio]
variable {Z : ℝ} {f : ℕ}


variable {G : ℝ} {D₀ D₁ : Set (ℕ → Ω)} {n : ℕ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ}
  {b : EarlierDrift} {E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "n₀" => (⌊A⌋₊:ℝ)

def SlidingMaskedEarlier (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (hk : k < endIndex) (e : s.Shot y) (uσ : σ ≤ 1/100) (g : BriefRule q hσ)
    (b : EarlierDrift) (Z G : ℝ) (n v o : ℕ) (D₀ D₁ : Set (ℕ → Ω)) :=
  ∀ (p : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
    ∃ B₀ : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 B₀ (contactCharge hσ uσ g b n G ((A^v)⁻¹*d.mildFullMajor hσ X H k)
        (Real.exp (-3*A)*H)) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.good → z ∉ D₀ → z ∉ D₁ → z ∈ (⋃ l ∈ I, T l) →
        ∃ j : Fin (2*(2*n)+1),
          let i := candidate θ (chosenPower Z) k j
          let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
          let f := largePower θ (chosenPower Z) (2*n)
          Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
          ‖d.shortPointOld e hσ hi X z p - d.shortJumpEdge e hσ hi X z p‖ ≤ B₀ z

theorem sliding_masked_earlier (hk : k < endIndex) (e : s.Shot y)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (endIndex))
    (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hp : d.SlidingLensPanel hσ X H g b Z (largePower θ (chosenPower Z) (2*n)) v o)
    (hc : d.BriefLocalCommon hk e X uσ g b n Z G D₀ D₁ E₀ E₁ E₂ Y₀ Y₁)
    (h₀' : Bound ν₀ 128 E₀ (Real.exp (-3*A)*H)) (h₁ : Bound ν₀ 128 E₁ (Real.exp (-3*A)*H))
    (h₂ : Bound ν₀ 128 E₂ (Real.exp (-3*A)*H)) (h₃ : Bound ν₀ 128 Y₀ (Real.exp (-3*A)*H))
    (h₄ : Bound ν₀ 128 Y₁ (Real.exp (-3*A)*H)) :
    d.SlidingMaskedEarlier hσ X H hk e uσ g b Z G n v o D₀ D₁ := by
  intro p ι I T hI hT
  let j₀ := 2*(2*n)+1
  let i (j : Fin j₀) := candidate θ (chosenPower Z) k j
  have hi (j : Fin j₀) : i j ≤ endIndex :=
    (candidate_le (p:=chosenPower Z) (θ:=θ) (k:=k) j.val).trans hk.le
  let Valid (j : Fin j₀) := Real.exp y/(n₀)^(dep) ≤ rad (i j) ∧ rad (i j) ≤ Real.exp y/(n₀)^Z
  let S := (⋃ l ∈ I, T l)
  let Q := (A^v)⁻¹*d.mildFullMajor hσ X H k
  let c := briefGain q hσ uσ
  let r := Real.exp y
  let F (j : Fin j₀) := d.briefBoxProbe hσ (hi j) X p r g.κ (briefUnit g A ((dep)*2))
  let D (j : Fin j₀) := stripWarmSize b.hκ (d.site (hi j)).S r b.L (Real.exp (2*b.κ)) A (A^3)
  let U (j : Fin j₀) := d.briefBoxProbe hσ (hi j) X (p.2,p.2) (A^3*r) b.κ (D j)
  have hQ : 0 ≤ Q := by
    have hl := d.fit.pos (Nat.zero_le (endIndex))
    have hk' := d.fit.pos hk.le
    have hh := (add_nonneg hH (mul_nonneg (Real.rpow_nonneg (div_nonneg hk'.le hl.le) _)
      ENNReal.toReal_nonneg)).trans (d.contact_current_height hσ hk.le X H)
    have ha := s.pos
    unfold Q mildFullMajor
    positivity
  have ha : 0 ≤ contactFirst hσ g * Q := by unfold contactFirst; positivity
  have hb : 0 ≤ contactSecond b * Q := by
    have := strip_warm_factor_nn b.hκ b.L (Real.exp_pos (2*b.κ)).le
    unfold contactSecond
    positivity
  have hc' : 0 ≤ c := by unfold c briefGain; positivity
  obtain ⟨B₀,hB,hz⟩ := contact_positive (S:=S) Valid F U E₀ E₁ E₂ Y₀ Y₁ ha hb hc' hG
    (fun j hj => hp (hi j) hk.le e hl hu hj.1 hj.2 p I T hI hT) h₀' h₁ h₂ h₃ h₄
  obtain ⟨P₀,hP,hc⟩ := hc
  refine ⟨B₀,hB,?_⟩
  filter_upwards [hP] with z hzp hgood hD₀ hD₁ hS
  obtain ⟨j,hj,hj',hu'⟩ := hc z z hzp hzp hgood hgood hD₀ hD₀ hD₁ hD₁ p
  refine ⟨j,hj,hj',?_⟩
  exact (hu' z (Or.inl rfl)).2.2.trans (hz z hS j ⟨hj,hj'⟩)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactResultOld : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal Alarm.OffBall Alarm.Selection
variable {r κ D : ℝ} {a v o : ℕ}


section
variable [HeatRatio]
variable {Z : ℝ} {f : ℕ}


variable {G : ℝ} {D₀ D₁ : Set (ℕ → Ω)} {n : ℕ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ}
  {b : EarlierDrift} {E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "n₀" => (⌊A⌋₊:ℝ)

def SlidingEarlierPaid (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (hk : k < endIndex) (e : s.Shot y) (Z C : ℝ) (n v o : ℕ) (D₀ D₁ : Set (ℕ → Ω)) :=
  ∀ (p : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
    ∃ B₀ : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 B₀ (C*((A^v)⁻¹*d.mildFullMajor hσ X H k)) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.good → z ∉ D₀ → z ∉ D₁ → z ∈ (⋃ l ∈ I, T l) →
        ∃ j : Fin (2*(2*n)+1),
          let i := candidate θ (chosenPower Z) k j
          let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
          let f := largePower θ (chosenPower Z) (2*n)
          Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
          ‖d.shortPointOld e hσ hi X z p - d.shortJumpEdge e hσ hi X z p‖ ≤ B₀ z

end


end Board
end Gauge
end Critical.Shield.Method.Vary
end

