import PaperAlignment.EarlierBriefLocalConstruct

/-! The signed outer kernel is obtained before the entire boundary operator is specified. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefSignedOldUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {σ J₀ C₀ δ₀ ξ F G Z : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {g : BriefRule q hσ} {v : ℕ → Ω} {p : PT}
local notation "n₀" => (⌊A⌋₊:ℝ)

def BriefSignedOld (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (g : BriefRule q hσ) (n : ℕ) (p : PT) (v : ℕ → Ω) :=
  let b := d.site hi
  let a := d.point e
  let r := Real.exp y
  let V := fun x => Shot.returned a b v (Shot.shortNormal a hσ x)
  let D := briefUnit g A n
  let E := pulseLoss a.S b.S (g.L*A^2) A g.γ
  ∃ K : PT → ℂ, StripKernel p r g.κ (D/r^8) K ∧
    ∀ T : Op,
    ‖((a.S^3*b.base^2:ℝ):ℂ)*⟪V p.1,T (V p.2)⟫_ℂ -
      ∫ u, K u * Reading.shortReport b.positive hσ T u ∂ν₂‖ ≤ E*(b.S*‖T‖)

variable {d} {e}

theorem brief_signed_old {hi : i ≤ endIndex}
    (hA : 10 ≤ A) (hZ : 30 ≤ Z) (uσ : σ ≤ 1/100) (hσA : 1/σ+1 ≤ A)
    (hi' : i ≤ k) (hk : k < endIndex) (hr : Regime C N θ)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1)) (ht : Alarm.Thermal.Slender y)
    (hal : Real.exp y/(n₀)^f ≤ rad i) (hau : rad i ≤ Real.exp y/(n₀)^Z)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      d.room.self_of_nhds.Vacant v u (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) :
    d.BriefSignedOld hi e g (f*2) p v := by
  let b := d.site hi
  let a := d.point e
  let τ := s.scheduled d.fit d.small hi
  have ha := a.positive
  have hb := b.positive
  have hh := s.pos
  have hL := g.hL
  have hg := g.hγ
  have hR := Real.exp_pos y
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hb₀ := d.brief_scale_separation hi e hA hZ hσ hσA hau
  have hn := (d.point_ratios hi e hA hZ hal hau).2
  have hbr : b.S ≤ (Real.exp y)^2 := by
    rw [←d.point_time e]
    exact hb₀.trans (mul_le_of_le_one_left ha.le (uσ.trans (by norm_num)))
  obtain ⟨_,hl',hu'⟩ := d.shot_between hk hl hu
  have h₁ := (d.level_le hk.le hi' hr).trans hl'
  have hh₀ (u : UnitTorus) (hu₀ : u ∈ ({p.1,p.2} : Set UnitTorus)) :=
    g.solve d.room.self_of_nhds h₁ e.bound τ.arc e.arc (by linarith only [hA] : 2 ≤ A) ht hb₀ u v
      (d.point_vacant hi hu hu' (jump_vacancy (d:=d) hk hA (h u hu₀)))
  obtain ⟨K,hK,hv⟩ := ShellBill.strip_pair (p:=p) hb hbr hR ht.1 g.hκ hσ (uσ.trans (by norm_num))
    (by positivity : 0 < g.L*A^3/b.S^2) he (hh₀ p.1 (by simp)) (hh₀ p.2 (by simp))
  obtain ⟨V,hV,hv⟩ := strip_normalize hb (show 0 ≤ a.S^3*b.base^2 by positivity) hσ hK hv
  exact ⟨V,hV.raise (strip_scaled hh.le hR (d.point_time e) hb (Shot.Tariff.right b) hn),
    fun T => (hv T).trans (coeff_loss ha hb (Shot.Tariff.right b) (norm_nonneg _))⟩

#print axioms brief_signed_old


end Board
end Gauge
end Critical.Shield.Method.Vary
end