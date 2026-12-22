import PaperAlignment.CommonSegmentCharges
import PaperAlignment.CommonSegmentAllowance
import Critical.SpatialRestartOrbitKernels
import Critical.TransitArcMeanCorrect

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentOrbitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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

namespace Room

variable (h : s.Room w)
local instance commonSegmentOrbitSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonSegmentOrbitBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {α β₀ : ℝ} {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}


open LinearFlow.Meter.Trace.Growth
local notation "τ" => RealAxis.HeatSymbol.time


open Coordinates


variable {δ : ℝ}


local notation "α₀" => kinetic x
local notation "U₀" => s.gridPhase (s.grid.firstFace y) x

variable {m₀ : Coordinates.Kinetic}

/- Re-express a compensated tangent at the physical reference using the
same source. The transport acts on the correction as well as the mark. -/
omit [Nonempty Ω] in
theorem OrbitBundle.segment_source
    (h : OrbitBundle s j x t (kinetic x)
      (LinearFlow.Meter.moved (s.gridPhase j x) t a Y (kinetic x)) N ξ σ C α)
    (hg : Secure (s.gridPhase j x) t (kinetic x) K)
    (ha : Secure (s.gridPhase j x) t a M) :
    Nonempty (OrbitBundle s j x t a Y N ξ σ C α) := by
  obtain ⟨c,he,hr,hbase⟩ := h.supply
  refine ⟨⟨h.home,h.ht,c,he,hr,?_⟩⟩
  rw [c.correct_moved ha hg]
  rw [show ∀ Q, LinearFlow.Meter.moved (s.gridPhase j x) t (kinetic x) Q
    (kinetic x) = Q from fun Q => funext (moved_self _ _ _ _)] at hbase
  exact hbase

/- The physical reference, the base of the transported tangent and the
observation endpoint are three independently chosen matrices. -/
omit [Nonempty Ω] in
theorem OrbitBundle.segment_kernels
    (h : OrbitBundle s (s.grid.firstFace y) x (τ (-y)) a Y N ξ σ C α)
    (g : s.Shot y) (hx : ‖kinetic x‖ ≤ 1/32)
    (href₀ : Secure (U₀) (τ (-y)) (α₀) (τ (-y)/(β/2)))
    (ha : LinearFlow.Meter.SegmentSafe (U₀) (τ (-y)) a m₀ (τ (-y)/(β/2)))
    (ha₀ : ‖a‖ ≤ 1/32) (hm₀ : ‖m₀‖ ≤ 1/32)
    (ht : τ (-y) ≤ 1) (hπ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1)
    (hn : N ≤ A) (hs : 0 ≤ σ)
    (e : MeanWindow (β/2) heatCost ξ δ C α N) (q₀ : KernelReader W Y)
    (href : ReferenceWindow (β/2) heatCost β₀ N) (hk : α ≤ β₀) (hc : 1 ≤ C)
    (w : MotionReady W φ m B ξ C α N)
    (hl : -A ≤ y) (hy : y < -β*A)
    (hcol : ∀ hv : ‖kinetic x‖ ≤ 1/8,
      SingleColumn W h.ht (centeredColumn (U₀) (τ (-y)) (α₀) hv)
      (Real.sqrt (τ (-y))) (τ (-y)*(Real.sqrt N)⁻¹) N ξ C α) :
    (∀ i j, |LinearFlow.Meter.cosine (LinearFlow.Meter.mean ν₀
      (LinearFlow.Meter.residual (U₀) (τ (-y)) (α₀) a)) i j| ≤
        2101266*(N^ξ*(Real.sqrt N)⁻¹) + 524288*‖(α₀)-a‖^2) ∧
    Nonempty (Shot.SegmentKernelTests s (U₀) (τ (-y)) a m₀ L₀ Y N ξ σ) := by
  obtain ⟨outer,_,κ,hκ,hw,hf⟩ := e
  have hp := RealAxis.HeatSymbol.time_pos (-y)
  have hu := Real.sqrt_pos.mpr hp
  obtain ⟨p⟩ := Seed.cover hu
  have hv : ∀ z, Decay.Prepared ((U₀).V z) (Real.sqrt (τ (-y))) heatCost := by
    intro z
    rw [h.home.gridPhase_eq]
    intro ψ k hψ hk
    exact h.home.prior_prepared g.bound g.arc hu (Real.sq_sqrt hp.le).symm z hψ hk
  have hh : 0 < legLimit ξ N := by
    obtain ⟨_,_,_,_,_,hf',hs',_⟩ := hw
    linarith only [hf'.scale,hs']
  have cols {b : Coordinates.Kinetic}
      (hb : Secure (U₀) (τ (-y)) b (τ (-y)/(β/2))) (hz : ‖b‖ ≤ 1/32)
      (L : Coordinates.Kinetic) :
      TwinColumn s (s.grid.firstFace y) x p h.ht href₀.small hb.small L N
        (legLimit ξ N) (legLimit ξ N) κ := by
    have H : CloseColumn s (s.grid.firstFace y) x h.ht href₀.small hb.small N ξ C α :=
      outer.column hu (Real.sqrt_le_one.mpr ht) hπ (Real.sq_sqrt hp.le)
        h.home.cube (h.home.principal_gridPhase _) hv href₀ hb hx
        (fun {_} g => h.home.reaction_strong g)
        (h.home.switchedReader g.bound href₀ href₀.small).strong (hcol href₀.small)
    exact CloseColumn.twins h.home g.bound hx hb hz H ht hπ hv href hk hc hn hw p
  have hi := cols ha.origin ha₀ L₀
  constructor
  · have h₂ := hi.plain.rows (h.home.switchedReader g.bound ha.origin href₀.small)
    have h₃ : LinearFlow.Meter.Frame (U₀) (α₀) := by
      rw [h.home.gridPhase_eq]
      exact (g.mode_frame h.home).2.1
    have hN : 0 < N := by
      obtain ⟨_,_,_,_,_,_,_,_,hscale⟩ := outer
      exact zero_lt_one.trans_le hscale.large
    intro i j
    exact ha.origin.mean_terminal h₃ href₀.small ht h.ht hκ hN hh.le
      le_rfl hf h₂ i j
  obtain ⟨c,⟨read⟩,strong,base⟩ := h.supply
  have column (u : ℝ) (hv : u ∈ Ioo (0:ℝ) 1) :=
    read.marked_reader strong q₀ (h.home.kernelReader g.bound ha.origin) ha.origin
      (h.home.kernelReader g.bound (ha u (Ioo_subset_Icc_self hv)))
      (ha u (Ioo_subset_Icc_self hv))
  obtain ⟨control,hπ',L,H,c₀,hH,hbudget,hstable⟩ := w hn h.home g hl hy h.ht
  obtain ⟨reader⟩ := read.marked_reader strong q₀ (h.home.kernelReader g.bound ha.origin)
    ha.origin (h.home.kernelReader g.bound href₀) href₀
  have ends (u : ℝ) (h₀ : u ∈ Ioo (0:ℝ) 1) : ‖segmentAt a m₀ u‖ ≤ 1/32 := by
    rw [show segmentAt a m₀ u = (1-u) • a + u • m₀ by unfold segmentAt; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg h₀.1.le,Real.norm_of_nonneg (sub_nonneg.mpr h₀.2.le)]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha₀ (sub_nonneg.mpr h₀.2.le))
      (mul_le_mul_of_nonneg_left hm₀ h₀.1.le)).trans_eq (by ring)
  have prices (u : ℝ) (h₀ : u ∈ Ioo (0:ℝ) 1) :=
    hbudget.output hu (Real.sqrt_le_one.mpr ht) hπ' (Real.sq_sqrt hp.le)
      h.home.cube (h.home.principal_gridPhase _) hv href₀ (ha u (Ioo_subset_Icc_self h₀))
      (fun {_} g => h.home.reaction_strong g) reader.strong
      (by positivity) hn hH hstable base
  refine ⟨⟨κ,hκ,hf,legLimit ξ N,legLimit ξ N,hh.le,hh,le_rfl,le_rfl,p,h.ht,c,
    h.home.twin_column g.bound ha.origin href₀.small hi,
    fun u hv => h.home.twin_column g.bound (ha u (Ioo_subset_Icc_self hv)) href₀.small
      (cols (ha u (Ioo_subset_Icc_self hv)) (ends u hv) (-(a-m₀))),?_,?_⟩⟩
  · intro u hv
    obtain ⟨r⟩ := column u hv
    exact (hw.plain hu (zero_le_one.trans control.1) (by positivity) (prices u hv) p).rows r
  intro u hv'
  obtain ⟨r⟩ := column u hv'
  exact (hw.marked hp ht hπ (zero_le_one.trans control.1) r.strong (ends u hv') (-(a-m₀)) hs
    (prices u hv') p).rows
    ((r.scaleBy (refSum (τ (-y)) (segmentAt a m₀ u) 0:ℂ)).left
      (stripJet flatLeg (τ (-y)) (segmentAt a m₀ u) (-(a-m₀))))

#print axioms OrbitBundle.segment_kernels

end Room
end Gauge
end Critical.Shield.Method.Vary
