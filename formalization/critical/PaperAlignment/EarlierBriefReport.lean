import PaperAlignment.EarlierBriefFree

/-! One heat ratio at both endpoints of the earlier-boundary integral. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefReportUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem brief_return_input {δ : ℝ} (hδ : 0 < δ) (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) :
    Shot.returned a b z (Shot.shortNormal a hδ x) = ((a.base⁻¹:ℝ):ℂ) •
      Shot.returned a b z (Reading.shortPulse a hδ x) := by
  unfold Shot.returned Shot.shortNormal Reading.shortPulse
  rw [map_smul,map_smul,smul_sub]


theorem brief_old_pair {δ : ℝ} (hδ : 0 < δ) (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    let a := d.point e
    let b := d.site hi
    let input (x : UnitTorus) := returned a b z (shortNormal a hδ x)
    d.shortPointOld e hδ hi X z p =
      ((a.S^3*b.base^2:ℝ):ℂ)*⟪input p.1,d.current hi hi X z (input p.2)⟫_ℂ := by
  dsimp only [shortPointOld]
  rw [brief_return_input,brief_return_input,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_div,div_eq_mul_inv,←Complex.ofReal_inv,
    ←inv_pow,Complex.ofReal_pow ((d.point e).base⁻¹)]
  ring


variable {δ : ℝ} {hδ : 0 < δ}

def briefUnit (g : BriefRule q hδ) (A : ℝ) (n : ℕ) :=
  (stripPulse g.hκ*g.L)^2 * A^(n*7+6)

theorem brief_unit_nn (g : BriefRule q hδ) (hA : 0 ≤ A) (n : ℕ) : 0 ≤ briefUnit g A n := by
  unfold briefUnit
  positivity

variable {d} in
theorem brief_report {hi : i ≤ endIndex} {e : s.Shot y} {g : BriefRule q hδ}
    {z : ℕ → Ω} {p : PT} (ha₀ : 2 ≤ A)
    (hi' : ind i ≤ s.grid.firstFace y)
    (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus), d.room.self_of_nhds.Vacant z u
      (A^2*Real.exp y) (2*((d.site hi).S/16)) (ind i) (s.grid.firstFace y))
    (hu : Alarm.Thermal.Slender y) (hb₀ : (d.site hi).S ≤ δ*(d.point e).S)
    (hn : (d.point e).S/(d.site hi).S ≤ A^n) (X : TangentV)
    (hδ' : δ ≤ 1/32) :
    let b := d.site hi
    let a := d.point e
    let τ := s.scheduled d.fit d.small hi
    let T := d.current hi hi X z
    ∃ V : PT → ℂ, StripKernel p (Real.exp y) g.κ (briefUnit g A n/(Real.exp y)^8) V ∧
      ‖d.shortPointOld e hδ hi X z p - ∫ u, V u * d.shortRowEntry hδ hi X τ.bound τ.arc u z ∂ν₂‖ ≤
        pulseLoss a.S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) := by
  intro b a τ T
  have ha := a.positive
  have hb := b.positive
  have hA := s.pos
  have hL := g.hL
  have hg := g.hγ
  have hr := Real.exp_pos y
  have ht := Shot.Tariff.right b
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hbr : b.S ≤ (Real.exp y)^2 := by
    rw [←d.point_time e]
    exact hb₀.trans (mul_le_of_le_one_left ha.le (hδ'.trans (by norm_num)))
  have hh₀ (u : UnitTorus) (hu' : u ∈ ({p.1,p.2} : Set UnitTorus)) :=
    g.solve d.room.self_of_nhds hi' e.bound τ.arc e.arc ha₀ hu hb₀ u z (h u hu')
  obtain ⟨K,hK,hh⟩ := ShellBill.strip_pair (p:=p) hb hbr hr hu.1 g.hκ hδ hδ'
    (by positivity : 0 < g.L*A^3/b.S^2) he (hh₀ p.1 (by simp)) (hh₀ p.2 (by simp))
  obtain ⟨V,hV,hv⟩ := strip_normalize hb (show 0 ≤ a.S^3*b.base^2 by positivity) hδ hK hh
  refine ⟨V,hV.raise (strip_scaled hA.le hr (d.point_time e) hb ht hn),?_⟩
  have hrw (u : PT) : d.shortRowEntry hδ hi X τ.bound τ.arc u z = Reading.shortReport b.positive hδ T u :=
    d.strip_row hi X z hδ u
  simp_rw [hrw]
  rw [d.brief_old_pair]
  exact (hv T).trans (coeff_loss ha hb ht (norm_nonneg _))



#print axioms brief_report


end Board
end Gauge
end Critical.Shield.Method.Vary
end