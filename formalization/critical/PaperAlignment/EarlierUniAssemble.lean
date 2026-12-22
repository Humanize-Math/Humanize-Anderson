import PaperAlignment.EarlierUniCertificate
import PaperAlignment.EarlierBriefReplay

/-! The full earlier contribution equals one signed integral up to the six available physical remainders. Its deterministic majorant has polynomial mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniAssembleUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ} {δ₀ ξ G : ℝ} {M₀ M₁ M₂ : PT → ℂ}


variable {d} {e}

private theorem uni_sub_error {a b c d e f : ℂ} {A B C D : ℝ} (ha : ‖a-c‖ ≤ A)
    (hb : ‖b-d‖ ≤ B) (hc : ‖c-e‖ ≤ C) (hd : ‖d-f‖ ≤ D) :
    ‖a-b-(e-f)‖ ≤ A+C+(B+D) := by
  calc
    _ = ‖((a-c)+(c-e))-((b-d)+(d-f))‖ := by congr 1;abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ha hc)) ((norm_add_le _ _).trans (add_le_add hb hd)))

theorem uni_signed_earlier {hi : i ≤ endIndex} {e : s.Shot y} {E₁ E₂ Y₀ Y₁ Y₂ : ℝ}
    (h : d.UniCertificate hi e v uσ g a f δ₀ G p M₂)
    (hA : 10 ≤ A) (hG : 0 ≤ G) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2))
    (h₁ : d.EarlierProbeState (y:=y) i hi X v)
    (h₂ : d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) v E₁)
    (h₃ : d.mildMist hσ uσ y hi X v ≤ E₂)
    (h₄ : Hermitian (Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v)))
    (hy₀ : briefLocalTail g.hκ ((stripPulse g.hκ*g.L)^2) A σ (f*2*7+6) *
      ((d.site hi).S * ‖d.current hi hi X v‖) ≤ Y₀)
    (hy₁ : briefLocalTail a.hκ (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) A σ (f*2*9+42) *
      ((d.site hi).S * ‖d.current hi hi X v‖) ≤ Y₁)
    (hy₂ : pulseLoss (d.point e).S (d.site hi).S (g.L*A^2) A g.γ*
      ((d.site hi).S*‖d.current hi hi X v‖) ≤ Y₂) :
    let c := briefGain q hσ uσ
    ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p -
      (∫ u, M₂ u*d.briefWarmEntry hσ hi X u v ∂ν₂)‖ ≤
      Y₂+Y₀+(2*(c*(G*E₁+E₂)) + 2*(c*G)*Y₁) := by
  intro c
  obtain ⟨Y,K₀,K₁,hY,hold,hjump,rfl⟩ := h
  let F (u : PT) := d.briefWarmEntry hσ hi X u v
  have he (u : PT) : F u = Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v) u :=
    d.strip_row hi X v hσ u
  have hF : Continuous F := by
    rw [funext he]
    exact continuous_const.mul (continuous_physicalHeatSmoothedKernel
      (mul_pos hσ (d.site hi).positive) (d.current hi hi X v))
  have ha := s.pos
  have ha' : 1 ≤ A := by linarith only [hA]
  have hb : ‖d.shortPointOld e hσ hi X v p - ∫ u, K₀ u * F u ∂ν₂‖ ≤ Y₂ := by
    simp_rw [he]
    rw [d.brief_old_pair]
    exact (hold.2 (d.current hi hi X v)).trans hy₂
  have hc := uni_signed_physical hjump hG hY h₁ h₂ h₃ h₄
  have hh := uni_trim (hσ:=hσ) (p:=p) uσ (Real.exp_pos y) g.hκ (brief_unit_nn g ha.le (f*2)) le_rfl
    zero_le_one hold.1.1 (fun u => by rw [one_mul]; exact uni_old_bound hold u) hy₀
  dsimp only at hh
  rw [one_mul] at hh
  have hm := strip_warm_size_bound a.hκ ha' (d.site hi).positive
    (Real.exp_pos (2*a.κ)).le (by positivity : 0 ≤ A^3) le_rfl hr a.L
  have hD : 0 ≤ stripWarmSize a.hκ (d.site hi).S (Real.exp y) a.L (Real.exp (2*a.κ)) A (A^3) := by
    have := strip_warm_factor_nn a.hκ a.L (Real.exp_pos (2*a.κ)).le
    have := (d.site hi).positive
    unfold stripWarmSize
    positivity
  have hC : 0 ≤ 2*(c*G) := by unfold c briefGain; positivity
  have hj := uni_trim (hσ:=hσ) (p:=(p.2,p.2)) uσ (by positivity : 0 < A^3*Real.exp y) a.hκ hD hm
    hC hjump.1 (fun u => by rw [mul_assoc];exact hjump.2.1 u) hy₁
  change ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p -
    ∫ u, uniCombine A (Real.exp y) p K₀ K₁ u * F u ∂ν₂‖ ≤ _
  rw [uni_combine_eq hold.1.1 hjump.1 _ _ _ hF]
  exact uni_sub_error hb hc hh hj

def uniMass {hσ : 0 < σ} (g : BriefRule q hσ) (a : EarlierDrift) (uσ : σ ≤ 1/100) (G A : ℝ) (f : ℕ) :=
  briefUnit g A (f*2)*(radialCost (show 0 < g.κ/4 from div_pos g.hκ (by norm_num)))^2 +
    2*(briefGain q hσ uσ*G*(stripWarmFactor a.hκ a.L (Real.exp (2*a.κ)) * A^(f*2*9+42) *
      (radialCost (show 0 < a.κ/4 from div_pos a.hκ (by norm_num)))^2))

theorem uni_mass_bound {hi : i ≤ endIndex} {g : BriefRule q hσ} {p : PT} {uσ : σ ≤ 1/100} {a : EarlierDrift}
    (hA : 10 ≤ A) (hG : 0 ≤ G) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2)) :
    Integrable (d.uniMajorant hi y uσ g a f G p) ν₂ ∧
      (∫ u, d.uniMajorant hi y uσ g a f G p u ∂ν₂) ≤ uniMass g a uσ G A f := by
  have ha := s.pos
  have hm := strip_warm_size_bound a.hκ (by linarith only [hA] : 1 ≤ A) (d.site hi).positive
    (Real.exp_pos (2*a.κ)).le (by positivity : 0 ≤ A^3) le_rfl hr a.L
  have hw := strip_warm_mass a.hκ (d.site hi).positive (Real.exp_pos y)
    (by positivity : 0 < A^3) (Real.exp_pos (2*a.κ)).le (p.2,p.2) a.L A
  have hd := strip_envelope_int p (Real.exp y) g.κ (briefUnit g A (f*2)/(Real.exp y)^8)
  have hc : 0 ≤ briefGain q hσ uσ*G := by unfold briefGain;positivity
  have hu := (hw.1.const_mul (briefGain q hσ uσ*G)).const_mul 2
  refine ⟨hd.add hu,?_⟩
  unfold uniMajorant uniWeight
  dsimp only
  rw [integral_add hd hu,integral_const_mul,integral_const_mul]
  exact add_le_add (strip_mass (brief_unit_nn g ha.le (f*2)) (Real.exp_pos y) g.hκ p)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hw.2.2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))) hc) (by norm_num))


end Board
end Gauge
end Critical.Shield.Method.Vary
end