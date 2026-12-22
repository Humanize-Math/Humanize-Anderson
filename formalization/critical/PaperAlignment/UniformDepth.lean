import PaperAlignment.TargetBalance
import PaperAlignment.UniformSupply

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformDepthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

namespace FlatBoard

theorem constant_target_depth {ρ₀ : ℝ} (hz : v.TargetTrack J R T ρ₀ p z c)
    (hρ : |ρ₀| < R) (hR : 4800*R ≤ Real.sqrt N)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hf : HasDerivAt (line₀) e r)
    (fr : v.FreeLevel ((line₀) r)) (win : v.WalkWindow J K C hb)
    (d₀ : Board v (secantInput L (secantPath p z c k i) r) L θ M)
    (p₀ : FlatBoard d₀.room.self_of_nhds θ S)
    (hd : d₀.good = d₀.room.self_of_nhds.safe (Board.level v L θ (Tangent.Radii.count L L θ)))
    (hp : p₀.good = d₀.room.self_of_nhds.safe (v.grid.firstFace (-β*L)))
    (hfil : d₀.FilteredAtEnd) (hend : p₀.MeasuredEnd)
    (hJ : 1024 < J) (hQ : 1 ≤ Q) (hc : 768*(48*(1024/β^2)) ≤ 1601*Q)
    (hn : 0 < N) (hu : L ≤ 2*N) (ht : 0 < t)
    (hk : ‖e.2.2‖ ≤ t) (hl : |t⁻¹*e.2.1| ≤ 800/Real.sqrt N)
    (hgain : |2*e.2.1|+‖e.2.2‖ ≤ 1601*t)
    (he : 12*L ≤ Real.exp (5*L)) (hsmall : L^(1/50:ℝ) ≤ L/4)
    (hlog : 100 ≤ Real.log L) (hj : RawJumpAt W φ m B J R θ S L)
    (hw : Board.SafeRawTrialAt W φ m B J R θ M S L)
    (huv : Board.ConstantTrialAt W φ m B J R θ M S L V) :
    let a := Tangent.Radii.radius L L θ 0
    let Y := fixedColumn a ((line₀) r).2.1 e
    let U := 1601*(Q*t)
    v.TerminalControl ((line₀) r) e U ∧ |Y.2.1| ≤ U ∧
      a^2*|e.1| + (p₀.terminalRows.series Y).largest p₀.grid.part.count ≤
        (1+V)*U := by
  intro a Y U
  obtain ⟨hterm,hfirst,_⟩ := target_balance hz hρ hR hi hr hf fr win d₀ p₀ hd hp hfil hend hJ hQ hc
    hn hu ht hk hl hgain he hsmall hlog hj hw
  have hmass : a^2 * |e.1| ≤ U := by
    change |-e.1*a^2| ≤ U at hfirst
    rwa [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg a),mul_comm] at hfirst
  have hU₀ : 2*t ≤ U := by
    unfold U
    linarith only [le_mul_of_one_le_left ht.le hQ,ht]
  have hU : 0 < U := by linarith only [hU₀,ht]
  have hj' : 4*U < J*U := mul_lt_mul_of_pos_right (by linarith only [hJ]) hU
  have harc := raw_speed_arc (x:=(line₀) r) p₀.grid.fit hn hu ht hU hU₀ hk hl
    (by rw [mul_comm]; exact hmass) hj'
  have hneg := hterm.rescale (-1)
  simp only [neg_one_smul,abs_neg,abs_one,one_mul] at hneg
  have hx : Trajectory.Body.Safe β J L ((line₀) r) :=
    (hz.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))).2.1
  have hin : MeanPath.Interior (v.sample ((line₀) r)) P R ρ₀ :=
    (hz.2 _ (segment_mem hi (Ioo_subset_Icc_self hr))).2.2
  have htrial := huv.apply hin hx fr hU hneg harc d₀ p₀ hd hp hfil hend
  refine ⟨hterm,hfirst,?_⟩
  rw [add_mul,one_mul]
  refine add_le_add hmass ((p₀.terminalRows.series Y).largest_le ?_)
  intro j hj
  change p₀.terminalRows.D j Y ≤ _
  rw [show Y = readingVelocity a ((line₀) r).2.1 (-e) from fixed_reading _ _ _]
  exact htrial.1 j hj

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
