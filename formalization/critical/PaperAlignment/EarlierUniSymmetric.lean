import PaperAlignment.EarlierBriefWarmSingle
import PaperAlignment.EarlierSplitComplex
import Critical.AnnulusFreeJointSymm

/-! The joint Gaussian response is symmetric on the operator domain by weak differentiation. This proves Hermitian symmetry of the actual short heat observations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniSymmetricUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

open scoped ComplexConjugate
local instance earlierUniSymmSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance earlierUniSymmBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "π₀" => coord (endLevel+1)

theorem uni_joint_symmetric (h : s.Room w)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, ∀ V : H, ∀ f g : UnitTorusDomain,
      ⟪h.jointRate π j z V f,(g:UnitTorusL2)⟫_ℂ =
      ⟪(f:UnitTorusL2),h.jointRate π j z V g⟫_ℂ := by
  have hp := h.observed π hj
  filter_upwards [hp] with z hz V f g
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape j) (h.measured_tape j) hp
    (h.tape j z) (h.combined π j V)
  have l := h.leg hj hz ha ht ch
  have hh := (Complex.continuous_conj.tendsto _).comp (l.slope g f)
  simp only [Function.comp_def,inner_conj_symm] at hh
  refine tendsto_nhds_unique ((l.slope f g).congr fun n => ?_) hh
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_sub_left,
    inner_sub_right,h.symmetric_velocity]

theorem uni_current_symmetric (hi : i < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, z ∈ d.good → ∀ f g : UnitTorusL2,
      ⟪d.current hi.le hi.le X z f,g⟫_ℂ = ⟪f,d.current hi.le hi.le X z g⟫_ℂ := by
  let V := forward (r₀) w.2.1.2.1 X
  have hj : ind i ≤ s.grid.k := (s.scheduled d.fit d.small hi.le).bound
  filter_upwards [uni_joint_symmetric (h₀) (π₀) hj,
    (ae_restrict_iff' ((h₀).safe_meas hj)).mp ((h₀).symmetric_inserted d.room V hj)]
      with z hq hT hz f g
  have ht := hT (d.safe i hi hz)
  rw [d.current_eq]
  refine sandwich_symmetric _ _ _ ?_ f g
  intro u t
  let F := (d.motion hi.le X).perturb.average volume z
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hU : d.U hi.le X (ind i) z = c • ((h₀).jointRate (π₀) (ind i) z F) := rfl
  change ⟪((h₀).tangentJet (ind i) z V - d.U hi.le X (ind i) z) u,(t:UnitTorusL2)⟫_ℂ =
    ⟪(u:UnitTorusL2),((h₀).tangentJet (ind i) z V - d.U hi.le X (ind i) z) t⟫_ℂ
  rw [hU]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_sub_left,
    inner_sub_right,hq F,ht]

theorem uni_report_hermitian (hi : i < endIndex) (X : TangentV) (hσ : 0 < σ) :
    ∀ᵐ v ∂ν₀, v ∈ d.good →
      Hermitian (Reading.shortReport (d.site hi.le).positive hσ (d.current hi.le hi.le X v)) := by
  filter_upwards [d.uni_current_symmetric hi X] with v hv hg u
  rw [Reading.short_report_pulse,Reading.short_report_pulse,map_mul,Complex.conj_ofReal,
    inner_conj_symm,hv hg]
  rfl


end Board
end Gauge
end Critical.Shield.Method.Vary
end