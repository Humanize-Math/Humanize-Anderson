import PaperAlignment.FractionBoard
import PaperAlignment.AmplitudeWorking
import PaperAlignment.AmplitudeInteger

/-! No change in the cap normalization. Its right hand side is A₁ q,
not the variance of the multiplied operator. At shared endpoints
both closed arcs are tested. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Critical.Amplitude (axisRead scalarLine threeRows LastAxis)

open TwoLoop.Return.Difference

variable [StandardBorelSpace Ω] [Nonempty Ω]
open Amplitude (scalarPath varianceSpeed)
variable {c Q E : ℝ} {a₀ : State}


open OffBall.Source.Scan
variable {H A₁ : ℝ}

def Gauge.ScalarCap (s : Gauge W φ m B N) (A₁ L c Q d : ℝ) : Prop :=
  let b := s.rolling L (Amplitude.state c Q d)
  ∀ i ≤ b.r.k, ∀ t ∈ b.r.arc i, t ≤ -N/100 → |heightAt b P i t| ≤ A₁*Q

theorem Gauge.ScalarCap.through {s : Gauge W φ m B N} (hc : s.ScalarCap A₁ L c Q d)
    (h : Amplitude.Working β H N L c Q d) (hn : 65536 ≤ N) (hb : β ≤ 1)
    (hH : 0 < H) (hJ : H+1 ≤ J) (hL : 128*J < N) (hR : 0 < R) (hA : A₁ ≤ R) :
    Through (s.rolling L (Amplitude.state c Q d)) P (-N/100) (2*R) := by
  have hh := h.valid hn hb hH hJ hL
  have he : (s.rolling L (Amplitude.state c Q d)).i.variance = (d*Real.sqrt Q)^2 := by
    rw [← s.fixed_rolling h.lower]
    exact congrArg (·^2) (values (s.pos.trans_le h.lower) _ hh.toInside).2.1
  intro i hi t ht hy
  refine (hc i hi t ht hy).trans ?_
  rw [he,mul_pow,Real.sq_sqrt h.positive.le,← mul_assoc]
  have hd := (h.range hn).1
  have hl : 1 ≤ 10*d^2 := by nlinarith only [hd]
  apply mul_le_mul_of_nonneg_right _ h.positive.le
  linarith only [hA,mul_le_mul_of_nonneg_right hl hR.le]

def Gauge.ScalarConclusion (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B H A₁ C θ M E : ℝ) (n : ℕ) : Prop :=
  Nonempty (Gauge W φ m B n) ∧ ∀ (s : Gauge W φ m B n) (L c Q d : ℝ),
    Amplitude.Working β H n L c Q d → s.ScalarCap A₁ L c Q d →
    ∀ a₀ : State, IntegerDirection s L c Q d C θ M E a₀

open Gauge Gauge.Board

theorem Gauge.Board.FullFractions.scalar (h : FullFractions W φ m B)
    (hb : β ≤ 1/100000000) (hφ : Amplitude.SymmetricKernel φ)
    (hm : Amplitude.SymmetricProbes m) (hd : Amplitude.SymmetricKernel m.d.φ)
    (hH : 0 < H) (hA : 0 < A₁) :
    ∀ᶠ C in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ E : ℝ, ∀ᶠ n : ℕ in atTop, ScalarConclusion W φ m B H A₁ C θ M E n := by
  obtain ⟨R,hR,hr⟩ := (h.and (eventually_ge_atTop A₁)).exists
  obtain ⟨J,hJ,hj⟩ := (hR.and (eventually_ge_atTop (H+1))).exists
  filter_upwards [hJ,eventually_ge_atTop (0:ℝ)] with C hC hc
  intro θ ht hu
  filter_upwards [hC θ ht hu] with M hM
  intro E
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually hM,hn.eventually (fraction_tests (B:=B) W φ m J C E hb hc),
    hn.eventually (eventually_gt_atTop (128*J)),hn.eventually (eventually_ge_atTop (65536:ℝ)),
    hn.eventually (eventually_ge_atTop (10000*Amplitude.mixedCost))] with n he ht' hL hn' hN
  refine ⟨he.1,?_⟩
  intro s L c Q d hw ha a₀
  have hb' : β ≤ 1 := by linarith only [hb]
  have hp : (-L,Amplitude.state c Q d,a₀) ∈ Plate β J n := by
    change (n:ℝ) ≤ - -L ∧ - -L ≤ (⌊(n:ℝ)⌋₊:ℝ)+1 ∧
      Trajectory.Body.Safe β (2*J) (- -L) (Amplitude.state c Q d)
    rw [neg_neg,Nat.floor_natCast]
    exact ⟨hw.lower,hw.upper,hw.valid hn' hb' hH hj hL⟩
  have hy := ha.through hw hn' hb' hH hj hL (hA.trans_le hr) hr
  obtain ⟨hs,b₀,hb₀⟩ := he.2 s _ hp (by simpa only [neg_neg] using hy)
  obtain ⟨u,v,hv,hD⟩ := hb₀.scalar hN hp hφ hm hd (d:=d) (Amplitude.state_matrix c Q d)
  obtain ⟨hd₀,hd₁,_⟩ := hw.range hn'
  exact integer_direction (by linarith only [hn']) (b₀.scalar_direction rfl
    (by linarith only [hd₀]) hd₁ hw.positive hc hv hD (ht' b₀ hs hp v hD))

#print axioms Gauge.Board.FullFractions.scalar
end Critical.Shield.Method.Vary
