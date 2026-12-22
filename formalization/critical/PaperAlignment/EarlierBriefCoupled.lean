import PaperAlignment.EarlierStripCoherent
import PaperAlignment.EarlierBriefGeneral

/-! A single pair of physical kernels transports all velocities, with pointwise control of their difference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefCoupledUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {δ : ℝ} {hd : 0 < δ} {g : EarlierDrift}

def BriefCoupledAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (hd : 0 < δ)
    (g : EarlierDrift) (n : ℕ) (p : PT) (R : ℝ) (z z' : ℕ → Ω) :=
  let τ := s.scheduled d.fit d.small hi
  let r := Real.exp y
  let D := ((stripPulse g.hκ*g.L)^2 * A^(n*7+6))/r^8
  let U := Real.exp (-(g.α*(R/r)))
  let b := d.site hi
  let a := d.point e
  let E := pulseLoss a.S b.S (g.L*A^2) A g.γ
  let W := fun (K : PT → ℂ) (X : TangentV) (v : ℕ → Ω) =>
    ∫ u, K u * d.shortRowEntry hd hi X τ.bound τ.arc u v ∂ν₂
  ∃ K K' : PT → ℂ,
    StripKernel p r g.κ (3*D) K ∧ StripKernel p r g.κ D K' ∧
    StripKernel p r g.κ (2*D*U) (K-K') ∧
    (∀ X : TangentV,
      ‖d.shortPointOld e hd hi X z p - W K X z‖ ≤ 3*(E*(b.S*‖d.current hi hi X z‖))) ∧
    (∀ X : TangentV,
      ‖d.shortPointOld e hd hi X z' p - W K' X z'‖ ≤ E*(b.S*‖d.current hi hi X z'‖))

variable {d} in
theorem brief_coupled_report {hi : i ≤ endIndex} {e : s.Shot y} {g : EarlierDrift}
    {z z' : ℕ → Ω} {p : PT} {R : ℝ} (hR : 0 ≤ R)
    (hu : Alarm.Thermal.Slender y) (hd' : δ ≤ 1/32)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.briefColumns hd d.room.self_of_nhds hl e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z')
    (hb' : (d.site hi).S ≤ δ*(d.point e).S)
    (hn : (d.point e).S/(d.site hi).S ≤ A^n) :
    d.BriefCoupledAt hi e hd g n p R z z' := by
  let b := d.site hi
  let a := d.point e
  let τ := s.scheduled d.fit d.small hi
  have ha := a.positive
  have hb := b.positive
  have hα := g.hα
  have hr := Real.exp_pos y
  have hbr : b.S ≤ (Real.exp y)^2 := by
    rw [←d.point_time e]
    exact hb'.trans (mul_le_of_le_one_left ha.le (hd'.trans (by norm_num)))
  have he : Real.exp (-(g.α*(R/Real.exp y))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨K₁,K₂,K₃,hK₁,hK₂,hK₃,hK⟩ :=
    strip_scaled_dual (p:=p) s.pos hr (d.point_time e) hb (sq_nonneg _) (Shot.Tariff.right b)
      hn hbr hu.1 g.hκ hd hd' g.hL (Real.exp_pos _).le he g.hγ
      (h p.1 (by simp)).2.1 (h p.2 (by simp)).1 (h p.2 (by simp)).2.1
      (h p.1 (by simp)).2.2 (h p.2 (by simp)).2.2
  let F (v : ℕ → Ω) (T : Op) :=
    ((a.S^3*b.base^2:ℝ):ℂ) * ⟪Shot.returned a b v (Shot.shortNormal a hd p.1),
      T (Shot.returned a b v (Shot.shortNormal a hd p.2))⟫_ℂ
  let E := pulseLoss a.S b.S (g.L*A^2) A g.γ
  have hh (v : ℕ → Ω) : F v 0 = 0 := by
    simp only [F,ContinuousLinearMap.zero_apply,inner_zero_right,mul_zero]
  have hc := strip_coherent (hb:=hb) (hd:=hd) (E:=E*b.S) he (by have := s.pos;positivity)
    (hh z) (hh z') hK₁ hK₂ hK₃ (by
      intro W T T'
      exact (hK T T').trans_eq (by unfold E;ring))
  obtain ⟨K,K',h₁,h₂,h₃,h₄,h₅⟩ := hc
  refine ⟨K,K',h₁,h₂,h₃,?_,?_⟩
  · intro X
    simp_rw [d.strip_row]
    rw [d.brief_old_pair]
    exact (h₄ (d.current hi hi X z)).trans_eq (by unfold E;ring)
  intro X
  simp_rw [d.strip_row]
  rw [d.brief_old_pair]
  exact (h₅ (d.current hi hi X z')).trans_eq (by unfold E;ring)

#print axioms brief_coupled_report


end Board
end Gauge
end Critical.Shield.Method.Vary
end