import PaperAlignment.EarlierBriefLocalCosts

/-! Local integral estimates at the selected boundary, including every intervening insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefLocalAtUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ r κ D D₀ Z G : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {g : BriefRule q hσ} {v : ℕ → Ω} {p : PT}

def briefBoxProbe (d : Board s w N θ M) (hσ : 0 < σ) (hi : i ≤ endIndex) (X : TangentV)
    (p : PT) (r κ D : ℝ) (v : ℕ → Ω) :=
  let V := (stripBox p (A^3*r)).indicator (stripEnvelope p r κ (D/r^8))
  ∫ u, V u * ‖d.briefWarmEntry hσ hi X u v‖ ∂ν₂

variable {d} {e}

theorem brief_box_price {hi : i ≤ endIndex} {X : TangentV} (uσ : σ ≤ 1/100)
    (hr : 0 < r) (hk : 0 < κ) (hD : 0 ≤ D) (hh : D ≤ D₀*A^f)
    (hpaid : briefLocalTail hk D₀ A σ f * ((d.site hi).S * ‖d.current hi hi X v‖) ≤ R) :
    (∫ u, stripEnvelope p r κ (D/r^8) u * ‖d.briefWarmEntry hσ hi X u v‖ ∂ν₂) ≤
      d.briefBoxProbe hσ hi X p r κ D v + R := by
  let b := d.site hi
  let T := d.current hi hi X v
  have hb := d.fit.pos hi
  have hb' : rad i ≤ 1 := (Real.log_nonpos_iff hb.le).mp ((d.radius_upper hi).trans
    (by linarith only [s.pos]))
  have hS : b.S ≤ 1 := by
    change (d.site hi).S ≤ 1
    rw [d.site_time]
    exact pow_le_one₀ hb.le hb'
  let F (u : PT) := d.briefWarmEntry hσ hi X u v
  have he (u : PT) : F u = Reading.shortReport b.positive hσ T u :=
    d.strip_row hi X v hσ u
  have hF : Continuous F := by
    rw [funext he]
    exact continuous_const.mul (continuous_physicalHeatSmoothedKernel (mul_pos hσ b.positive) T)
  have hf (u : PT) : ‖F u‖ ≤ shortProbeConstant σ * (b.S*‖T‖) := by
    rw [he];exact strip_short_report hσ b.positive hS (uσ.trans (by norm_num)) T u
  have hB := (norm_nonneg _).trans (hf p)
  refine (strip_positive_cut (A:=A) (p:=p) hr hk hD hB hF hf).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (Real.exp_pos _).le) hB).trans ?_
  unfold briefLocalTail at hpaid
  rw [←mul_assoc]
  exact hpaid

def BriefLocalAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (n f : ℕ) (P : ℝ) (p : PT) (v : ℕ → Ω) (E₀ E₁ E₂ Y₀ Y₁ : ℝ) :=
  let r := Real.exp y
  let c := briefGain q hσ uσ
  let tile := (Seed.cover (d.fit.pos hi)).some
  let D := stripWarmSize a.hκ (d.site hi).S r a.L (Real.exp (2*a.κ)) A (A^3)
  let H := d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p
  let V₀ := d.briefBoxProbe hσ hi X p r g.κ (briefUnit g A (f*2)) v
  let V₁ := d.briefBoxProbe hσ hi X (p.2,p.2) (A^3*r) a.κ D v
  d.BriefWarmAt hi e X uσ g a n f P p v E₀ E₁ E₂ ∧
  (∀ q ∈ ({p,(p.2,p.2)} : Set PT), ∃ I J : Finset (Fin tile.n),
    (I.card:ℝ) ≤ (2*(A^(f+6)+2)+1)^4 ∧ (J.card:ℝ) ≤ (2*(A^(f+6)+2)+1)^4 ∧
    ∀ u ∈ stripBox q (A^3*(A^3*r)), tile.label u.1 ∈ I ∧ tile.label u.2 ∈ J) ∧
  ‖H‖ ≤ V₀+c*P*V₁ + ((E₀+c*(P*E₁+E₂))+(Y₀+c*P*Y₁))

theorem brief_local_at {hi : i ≤ endIndex} {X : TangentV} {uσ : σ ≤ 1/100}
    {E₀ E₁ E₂ Y₀ Y₁ : ℝ} (hA : 10 ≤ A) (hZ : 30 ≤ Z) (hG : 0 ≤ G)
    (hal : Real.exp y/(⌊A⌋₊:ℝ)^f ≤ rad i) (hau : rad i ≤ Real.exp y/(⌊A⌋₊:ℝ)^Z)
    (h : d.BriefWarmAt hi e X uσ g a n f G p v E₀ E₁ E₂)
    (hy₀ : briefLocalTail g.hκ ((stripPulse g.hκ*g.L)^2) A σ (f*2*7+6) *
      ((d.site hi).S * ‖d.current hi hi X v‖) ≤ Y₀)
    (hy₁ : briefLocalTail a.hκ (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) A σ (f*2*9+42) *
      ((d.site hi).S * ‖d.current hi hi X v‖) ≤ Y₁) :
    d.BriefLocalAt hi e X uσ g a n f G p v E₀ E₁ E₂ Y₀ Y₁ := by
  have ha := s.pos
  have ha' : 1 ≤ A := by linarith only [hA]
  have hb := d.fit.pos hi
  have hb' : rad i ≤ 1 := (Real.log_nonpos_iff hb.le).mp ((d.radius_upper hi).trans
    (by linarith only [s.pos]))
  have hn : (0:ℝ) < ⌊A⌋₊ := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hc : Real.exp y ≤ A^f*rad i := ((div_le_iff₀' (by positivity : 0 < (⌊A⌋₊:ℝ)^f)).mp hal).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.floor_le ha.le) f) hb.le)
  refine ⟨h,fun q _ => strip_positive_cells q ha' hb hb' hc,?_⟩
  have hb₀ := d.point_ratios hi e hA hZ hal hau
  rw [d.point_time] at hb₀
  have hm := strip_warm_size_bound a.hκ ha' (d.site hi).positive
    (Real.exp_pos (2*a.κ)).le (by positivity : 0 ≤ A^3) le_rfl hb₀.2 a.L
  have hD : 0 ≤ stripWarmSize a.hκ (d.site hi).S (Real.exp y) a.L (Real.exp (2*a.κ)) A (A^3) := by
    have := strip_warm_factor_nn a.hκ a.L (Real.exp_pos (2*a.κ)).le
    have := (d.site hi).positive
    unfold stripWarmSize
    positivity
  have h₁ := brief_box_price (hσ:=hσ) (p:=p) uσ (Real.exp_pos y) g.hκ (brief_unit_nn g ha.le (f*2)) le_rfl hy₀
  have h₂ := brief_box_price (hσ:=hσ) (p:=(p.2,p.2)) uσ (by positivity : 0 < A^3*Real.exp y) a.hκ hD hm hy₁
  have h₃ : 0 ≤ briefGain q hσ uσ*G := by unfold briefGain; positivity
  obtain ⟨_,_,_,_,_,_,h₄,_⟩ := h
  refine h₄.trans ((add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ h₃)) le_rfl).trans_eq ?_)
  ring

#print axioms brief_local_at



end Board
end Gauge
end Critical.Shield.Method.Vary
end