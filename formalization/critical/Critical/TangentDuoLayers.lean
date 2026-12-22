import Critical.TangentDuoRate
import Critical.SpatialRestartMacroRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoLayersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoLayersSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoLayersBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)

theorem earlier_remote (u₀ : s.Shot y) (hi : (head₁) < s.grid.k)
    (hV : b.EarlierSize k X v a H c) (hH : 0 < H)
    {E L : ℝ} (hh : SlotSize (h.contact u₀.bound u₀.arc) (A^3*Real.exp y) L E)
    {r κ Y T : ℝ}
    (hrow : HeatRows ((ν₀).restrict (h.safe (head₁))) (b.earlierMark k X v a u₀) (h.contact u₀.bound u₀.arc).positive Y)
    (hR : 20000000*(A^3*Real.exp y) ≤ R)
    (hfee : 4096*L^11*Real.sqrt E*(H+‖Trajectory.Body.kinetic v.2.1‖ +
      2*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y)
    {x y₁ : UnitTorus} (hxy : R/240 ≤ dist x y₁)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀}
    (hF : ∀ᵐ z ∂((ν₀).restrict (h.safe (head₁))), LocalLeg (warm_pos (h.contact u₀.bound u₀.arc).positive) (F z) x r κ T)
    (hG : ∀ᵐ z ∂((ν₀).restrict (h.safe (head₁))), LocalLeg (warm_pos (h.contact u₀.bound u₀.arc).positive) (G z) y₁ r κ T) :
    Capped ((ν₀).restrict (h.safe (head₁))) 128 (fun z => (((h.contact u₀.bound u₀.arc).S^3:ℝ):ℂ)*⟪F z,b.earlierMark k X v a u₀ z (G z)⟫_ℂ)
      ((T*T)*(radialCost (half_pos hκ)*r^4*(quietRate κ R r*Y))) := by
  refine hrow.suppressed ?_ hκ hr hu hT hT hF hG
  intro u hz
  refine (b.terminal_single u₀ hi hV hH hh u ?_).mono hfee
  have hp := dist_triangle x u.1 y₁
  rw [dist_comm x u.1] at hp
  have ha := s.pos
  have hv := Real.exp_pos y
  linarith only [hR,hz,hxy,hp,dist_triangle u.1 u.2 y₁,
    show 0 ≤ A^3*Real.exp y by positivity]

theorem earlier_nearby (hd : DecisionJets W φ m B)
    (u₀ : s.Shot y) (hi : (head₁) ≤ l) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hw : A ≤ -w.1) (hk : (level) k ≤ l) (hθ : 0 < θ)
    (hφ : 2*φ.radius ≤ (r₁)) (hm' : m.d.φ.radius ≤ (r₁)) (ha' : m.dependency ≤ A)
    (hR' : 80*(r₁)*Real.exp t ≤ R)
    (hV : b.EarlierSize k X v a H c) (hH : 0 < H)
    {E L : ℝ} (hh : SlotSize (h.contact u₀.bound u₀.arc) (A^3*Real.exp y) L E)
    {r κ Y T : ℝ}
    (hrow : HeatRows ((ν₀).restrict (h.safe (head₁))) (b.earlierMark k X v a u₀) (h.contact u₀.bound u₀.arc).positive Y)
    (hR : 20000000*(A^3*Real.exp y) ≤ R)
    (hfee : 4096*L^11*Real.sqrt E*((H+‖Trajectory.Body.kinetic v.2.1‖) +
      4*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y)
    {x y₁ : UnitTorus} (hxy : dist x y₁ ≤ R/240)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀} {Q : Set Z₀} (hQ : Q ⊆ h.safe l)
    (hF : ∀ z, LocalLeg (warm_pos (h.contact u₀.bound u₀.arc).positive) (F z) x r κ T)
    (hG : ∀ z, LocalLeg (warm_pos (h.contact u₀.bound u₀.arc).positive) (G z) y₁ r κ T)
    (hF' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (h.contact u₀.bound u₀.arc).positive) (F z.1 - F z.2) x r κ (T * quietRate κ R r))
    (hG' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (h.contact u₀.bound u₀.arc).positive) (G z.1 - G z.2) y₁ r κ (T * quietRate κ R r)) :
    Capped ((twins W (testing R x)).restrict (Q ×ˢ Q)) 128
      (fun z => (((h.contact u₀.bound u₀.arc).S^3:ℝ):ℂ)*⟪F z.1,b.earlierMark k X v a u₀ z.1 (G z.1)⟫_ℂ -
        (((h.contact u₀.bound u₀.arc).S^3:ℝ):ℂ)*⟪F z.2,b.earlierMark k X v a u₀ z.2 (G z.2)⟫_ℂ)
      (2*feeRate hκ*r^4*T^2*Y*quietRate κ R r) := by
  have h₁ := Twin.first ν₀ (OffBall.rawInfo W (testing R x)).le
  have h₂ := Twin.second ν₀ (OffBall.rawInfo W (testing R x)).le
  have hb : MeasurableSet (h.safe (head₁)) :=
    h.safe_meas u₀.bound
  have hQ' : Q ⊆ h.safe (head₁) := hQ.trans (Shot.later_safe h hi)
  have h₁' := hrow.lift (T:=Q ×ˢ Q) h₁ hb (fun _ hz => hQ' hz.1)
  have h₂' := hrow.lift (T:=Q ×ˢ Q) h₂ hb (fun _ hz => hQ' hz.2)
  refine h₁'.transferred (F:=fun z => F z.1) (G:=fun z => G z.1)
    (F':=fun z => F z.2) (G':=fun z => G z.2) h₂' ?_ hκ hr hu hT
    (.of_forall fun z => hF z.1) (.of_forall fun z => hG z.2) hF' hG'
  intro u hz
  have ha := s.pos
  have hv := Real.exp_pos y
  have hm : 0 ≤ A^3*Real.exp y := by positivity
  have h₃ : dist u.2 x ≤ R/10 := by
    rw [dist_comm x y₁] at hxy
    linarith only [hz,hR,hm,hxy,dist_nonneg (x:=u.1) (y:=x),dist_triangle u.2 y₁ x]
  have hc := b.terminal_double hd u₀ hi hl ht hw hk hθ hφ hm' ha' hR' hR hV hH x u h₃ hh
  have hm' := Measure.restrict_mono (Set.prod_mono hQ hQ)
    (le_refl (twins W (testing R x)))
  have hb' := hfee.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrow.nonneg)
    (quietRate_pos κ R r).le)
  refine ((hc.mono_measure hm').mono hb').major (.of_forall fun z => ?_)
  simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub,le_refl]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
