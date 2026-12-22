import PaperAlignment.PowerLensContactWindows

/-! The two nonnegative truncated integrals in the restart expansion satisfy
    the same-order cutoff estimate at every eligible deterministic boundary. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactPanel : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def LensPanel (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (g : BriefRule q hσ) (b : EarlierDrift) (Z : ℝ) (f v o : ℕ) :=
  ∀ {i k} (hi : i ≤ endIndex) (_hk : k ≤ endIndex) {y : ℝ} (_e : s.Shot y),
    rad k ≤ Real.exp y → Real.exp y ≤ rad (endIndex) →
    Real.exp y/(⌊A⌋₊:ℝ)^f ≤ rad i → rad i ≤ Real.exp y/(⌊A⌋₊:ℝ)^Z →
    ∀ (p : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
      (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
      let S := (⋃ l ∈ I, T l)
      let r := Real.exp y
      let D := stripWarmSize b.hκ (d.site hi).S r b.L (Real.exp (2*b.κ)) A (A^3)
      let Q := (A^v)⁻¹*d.mildFullMajor hσ X H k
      Bound ν₀ 128 (S.indicator (d.briefBoxProbe hσ hi X p r g.κ (briefUnit g A (f*2))))
        ((stripPulse g.hκ*g.L)^2*(radialCost (show 0 < g.κ/4 by have := g.hκ; positivity))^2*Q) ∧
      Bound ν₀ 128 (S.indicator (d.briefBoxProbe hσ hi X (p.2,p.2) (A^3*r) b.κ D))
        (stripWarmFactor b.hκ b.L (Real.exp (2*b.κ)) *
          (radialCost (show 0 < b.κ/4 by have := b.hκ; positivity))^2*Q)

theorem lens_panel
    (hc : d.LensEarlyControl hσ X H f (v+(f*2*9+42)) o)
    (hH : 0 ≤ H) (hZ : 30 ≤ Z) (g : BriefRule q hσ) (b : EarlierDrift) :
    d.LensPanel hσ X H g b Z f v o := by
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
