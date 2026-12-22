import Critical.TangentDuoSpinSame
import Critical.SpatialRestartMacroRead
import Critical.TangentSlotNearRates
import Critical.SpatialRestartRelayGuard
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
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

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}

open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}

open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h

open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical

local notation "L₁" => annulus A θ
local instance duoSpinStartSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinStartBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


variable {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ] {k : ℕ}
local notation "size" => 15*(D₀*Real.log A)*b.grid.scale k
local notation "b₀" => A^3*Real.exp (b.grid.atTime i)
local notation "H₀" => UnitTorusL2
local notation "Dᵣ" => UnitTorusDomain
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) ((level) i)

theorem spin_start (hd : DecisionJets W φ m B)
    (hk : k < endIndex) (hw : A ≤ -w.1)
    (hi : (level) i < s.grid.k) (hl : (level) i < (level) k)
    (hwidth : 2+2*φ.radius+2*m.d.φ.radius ≤ D₀*Real.log A)
    (x : UnitTorus) (hp : SharedPrefix W ((level) k) (testing (size) x) μ)
    (hR : 0 < (size)/5+(cost₀))
    (hP : 2*((size)/5+(cost₀))+2*m.padding φ h.data.i s.grid ((level) i) ≤ (size))
    (hM : 20000000*(b₀) ≤ size)
    (hV : b.EarlierSize k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H c) (hH : 0 < H)
    (p : Ends) (hx : dist p.2 x ≤ (size)*3/20)
    {E L : ℝ} (hh : SlotSize (b.front i) (b₀) L E) :
    let G := h.safe ((level) i)
    Capped (μ.restrict (G ×ˢ G)) 128
      (fun z => Reading.report (b.front i).positive (b.earlierMark k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (s.flat_shot b.grid i) z.1) p -
        Reading.report (b.front i).positive (b.earlierMark k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (s.flat_shot b.grid i) z.2) p)
      (4096*L^11*Real.sqrt E*((H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖) +
        4*(Real.exp (c*A)*H))) := by
  intro G
  let r := s.flat_shot b.grid i
  let v := forward (r₀) w.2.1.2.1 X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  let V := H+‖kinetic v.2.1‖
  let C := 4096*L^11*Real.sqrt E
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_one.trans hh.large) _)) (Real.sqrt_nonneg _)
  obtain ⟨Y,hY,hy⟩ := hV.2 _ r.bound
  let ν := μ
  have h₁ : MeasurePreserving Prod.fst ν ν₀ := hp.left
  have h₂' : MeasurePreserving Prod.snd ν ν₀ := hp.right
  have hh' : Bound ν 128 (fun _ => V) V :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)))
  have ht' := (hh'.add ((hY.lift _ h₁).add (hY.lift _ h₂') (by decide)) (by decide)).scale C
  rw [Real.norm_of_nonneg hC,show 2*(Real.exp (c*A)*H)+2*(Real.exp (c*A)*H) =
    4*(Real.exp (c*A)*H) by ring] at ht'
  refine ⟨_,ht'.mono_measure Measure.restrict_le_self,?_⟩
  have hG : MeasurableSet G := h.safe_meas r.bound
  apply (ae_restrict_iff' (hG.prod hG)).mpr
  have h₂ : Real.sqrt (s.grid.t (((level) i)+1)) ≤ 2*(b₀) :=
    (terminal_after hi r.arc).2.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le
        (one_le_pow₀ (by linarith only [s.large]))) (by norm_num))
  have h₃ : 0 ≤ (b₀) := by have := s.pos; positivity
  filter_upwards [b.spin_twin hd hk X hw hi hl hwidth x v hp hR hP,
    h₂'.quasiMeasurePreserving.ae (b.terminal_reach k X v a hi),
    h₁.quasiMeasurePreserving.ae hy,h₂'.quasiMeasurePreserving.ae hy] with z hz hT hy₁ hy₂ hv
  obtain ⟨hz₁,hz₂⟩ := hv
  have move (y₁ : UnitTorus) (hy : dist y₁ x ≤ 32769*(b₀) + (size)*3/20)
      (u : Dᵣ) (hu' : Inside (u:H₀) y₁ (b₀)) : Inside (u:H₀) x ((size)/5) := by
    filter_upwards [hu'] with v hv'
    intro he
    apply hv'
    intro hq
    apply he
    exact (dist_triangle v y₁ x).trans
      ((add_le_add (show dist v y₁ ≤ (b₀) from hq) hy).trans (by linarith only [hM,h₃]))
  have hq : dist p.2 x ≤ 32769*(b₀) + (size)*3/20 := by linarith only [h₃,hx]
  unfold earlierMark
  refine (hh.report_east v.2.1 (b.earlierJet k X v a ((level) i) z.2)
    (b.earlierJet k X v a ((level) i) z.1) (z := z.2) (z' := z.1) hH ?_ ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hy₁ hy₂)) hC)
  · intro hxy u h'
    apply (show s.potentialAt ((level) i) w z.1 (u:H₀) = s.potentialAt ((level) i) w z.2 (u:H₀) →
        (h.contact r.bound r.arc).b.V z.1 (u:H₀) = (h.contact r.bound r.arc).b.V z.2 (u:H₀) by
      rw [h.potential,h.potential]; exact fun h => h)
    apply hz.1
    rcases h' with h'|h'
    · exact move p.1 ((dist_triangle _ p.2 _).trans (add_le_add hxy hx)) u h'
    exact move p.2 hq u h'
  · intro u f _ hv'
    obtain ⟨hv,he'⟩ := hz.2 hz₁ hz₂ (f:H₀) (move p.2 hq f hv')
    simp only [earlierJet,Room.correctedJet,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,hv,he']
  · intro hxy u f hu' hv'
    rw [←inner_conj_symm]
    have he : (b₀) + Real.sqrt (s.grid.t (((level) i)+1)) + (b₀) < dist p.2 p.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,Real.sqrt_nonneg (s.grid.t (((level) i)+1))]
    rw [show ⟪b.earlierJet k X v a ((level) i) z.2 (f:H₀),(u:H₀)⟫_ℂ = 0 from
      hT hz₂ hv' hu' he,map_zero]



end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
