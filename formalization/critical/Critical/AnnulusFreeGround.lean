import Critical.SpatialRestartRelayPaid
import Critical.AnnulusFreeClippedFirst
import Critical.AnnulusFreeDirections
import Critical.AnnulusFreeRowReal
import Critical.AnnulusFreeExpectation
import Critical.AnnulusFreeRegistered
import Critical.AnnulusConstantUse
import Critical.AnnulusFreeFlat
import Critical.AnnulusFreeReceipt
import Critical.AnnulusFreeFitted
import Critical.AnnulusFreeCollar

/-! Physical specialization of the two centered row estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance whirlGroundedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)


local instance whirlGroundVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

open FreeSum
local notation "c₁" => 256*(1+|M|)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cubic_direction [NeZero (ord)] (hj : j < endIndex) (t : UnitTorus)
    (b : Response (ν₀) (ord) (D₀)) (hb : b.basis = d.rowBasis hj t) :
    b.constantMode = oneSlot (0:Fin (endLevel+1)) (probeCell univ MeasurableSet.univ) := by
  rw [Response.constantMode,hb]
  exact basis_total (n:=ord) (endLevel) t

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rowDen_estimate (hj : j < endIndex) (hd : d.Calibrated hj.le) :
    w.2.1.2.1/4 ≤ |d.rowDen hj| := by
  unfold rowDen
  rw [hd.1]
  exact hd.2.1.trans (neg_le_abs _)

def ProjectedRows (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N θ (GreenSum.roomCost β)) (hj : j < endIndex),
    letI := d.slice_pos hj
    let v := d.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ H₁ : Set (ℕ → Ω), MeasurableSet H₁ → (∀ᵐ z ∂ν₀, z ∈ H₁) →
      ∃ b : Response (ν₀) (Tangent.Radii.order N A θ j) (D₀),
        b.Y = (fun i z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) ∧
        b.primitive = (fun i z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z) ∧
        b.basis = d.rowBasis hj t ∧
        ∃ f : Fitted (OffBall.regions W) H₁ t (c₁)
          ((load₀).D j X + reserve N H/2) g (d.rowDen hj)
          ((reserve N H/2)/(2+4*v.envelope)) (localCap N θ) H (d.slice_order hj)
          v (d.rowNoise hj t) b (d.readRoot hj.le X) (d.rowTest hj.le)
          ((h₀).safe (level s N θ (j+1))) (d.rowBackground hj.le)
          (d.rowDirection hj.le X), f.ℓ = M*Real.log N

structure LocalArcs (X : TangentV) (j : ℕ) (g H : ℝ) : Prop where
  rows : d.ProjectedRows X j g H
  clip : d.AdmissibleClips X j H
  rare : d.RelayRare X j (N^(-1/100:ℝ)*H)
  drift : d.GreenObserved X j H

variable {d}
theorem LocalArcs.gaussian (p : d.LocalArcs X j g H)
    (hreg : Regime C N θ) (hmv : MovingProbes m) (hr : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ allowance N θ)
    (hg : 0 < g) (hq₀ : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ allowance N θ)
    (ht : 0 < θ) (hu : θ ≤ 1/100000000) (hD : (load₀).D j X ≤ H)
    (hden : ∀ hj : j < endIndex, g/4 ≤ |d.rowDen hj|)
    (hcal : ∀ hj : j < endIndex, d.Calibrated hj.le)
    (hfund : d.RowBudget ∧ Shot.transportStart β ≤ A ∧ Real.exp 100 ≤ N)
    (hp : SamplingBudget β N θ (c₁)) (hprev : d.SavedWindows X j H)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (he : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A))) :
    d.GaussianArcs X j g H (c₁) := by
  refine ⟨?_,p.drift⟩
  intro hc hj x
  letI := d.slice_pos hj
  have hn' := hp.shifted.1
  have hres : 0 ≤ reserve N H := by unfold reserve; positivity
  have hR := add_nonneg (d.reading_nonnegative X j hj.le).1
    (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2))
  have hw' : (ord:ℝ)*(d.exactView hj hc).w ≤ 2*Real.exp 1*N^θ := by
    change (ord:ℝ)*rad (j+1) ≤ 2*Real.exp 1*N^θ
    rw [mul_comm,←div_inv_eq_mul,inv_order hj]
    exact (d.fit.ratio hj).2
  have he' := (d.exactView hj hc).envelope_limit hn hu hp.price hw'
  have hl' := (d.exactView hj hc).envelope_small hn hu hp.price hw'
  have hlarge := (hp.kernel.1 (d.slice_order hj)).large
  filter_upwards [hprev.with_projection p.clip hmv hj hc hreg hfund.1 hn hh hu hlarge hq hr hs hhi hv he hl',p.rows hc hj,d.row_identities hj X (d.fit.positive.le.trans d.fit.low)] with t hpaid hraw h₀'
  obtain ⟨H₁,hm₁,hh₁,hE₁⟩ := d.row_collar hj X t hq.scale
  obtain ⟨b,hY,hT,hB,h₁,hℓ⟩ := hraw H₁ hm₁ hh₁
  have hv₀ := d.row_screened hj X t hq.scale b hB hT hm₁ hh₁ hE₁
  have hc' := hp.kernel.1 (d.slice_order hj)
  have hi := d.genuine hr hs hj hn hh hv hq hw t
  have hsignal := hi.signal.set_price (div_nonneg hi.signal.nn (by norm_num : (0:ℝ) ≤ 8))
    (fun i => (d.signal_price hr hs hj hn hh hv t i).mono (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hq.room_eighth hR))
  obtain ⟨Y,hY',hΔ,hcost⟩ := hpaid hsignal
  let h := h₁.data x hv₀ (zero_le_one.trans hq.low) hg hq₀
    hc'.distance hp.price hlarge hR
    (d.rowBackground_entry hj.le) (d.rowDirection_entry hj.le X) (d.rowTest_entry hj.le)
    (by rw [hY]; exact hsignal) Y hY' (by rw [hY]; exact hΔ) (by rw [hℓ]; exact hcost)
    (d.centeredCurrent_zero hj.le X hfund.1 hfund.2.1 hfund.2.2)
    (fun k => even_matrix (h₀).data.G k) (by
      filter_upwards [d.row_real hj hreg X,d.readRoot_eq hj hreg X] with z hz hy
      rw [hy]
      exact hz _)
  have hi₀ := h₀' b hY hT
  have hc₀ : Integrable (fun z => d.rowFunctional hj.le z b.constantMode) (ν₀) ∧
      d.rowDen hj = ∫ z, d.rowFunctional hj.le z b.constantMode ∂ν₀ := by
    rw [d.cubic_direction hj t b hB]
    exact d.uniform_integral hj (hcal hj)
  have hc₁ := d.centeredCurrent_integral hj.le X hfund.1 hfund.2.1 hfund.2.2
  have he : b.Supplied (OffBall.regions W).completed t N θ (c₁)
      ((load₀).D j X + reserve N H/2) (localCap N θ) (d.rowNoise hj t) :=
    ⟨by rw [hY]; exact hi.signal,hi.noise,hi.positive,hi.cost,
      by rw [hB]; exact hi.unit,by rw [hT]; exact hi.primitive⟩
  have hres' : reserve N H ≤ H := by
    have hu' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hp.price.positive]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn]) (by norm_num)
    unfold reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hh,hh]
  have hR' : (load₀).D j X + reserve N H/2 ≤ 2*H := by
    linarith only [hres',hD,hh]
  have he'' := scaled_fee hn hh (d.exactView hj hc).envelope_nn he'
  refine ⟨b,hY,hT,hB,⟨(h.readings hi₀ hc₀ hc₁ he hn ht hu hR hR' (hden hj) he'').install (hp.kernel.1 (d.slice_order hj)) hR ?_ ?_⟩⟩
  · exact fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (d.slice_order hj) k y
  · exact fun k y => move_upper (Nat.pos_of_ne_zero (NeZero.ne _)) (d.slice_order hj) k y

end Board
end Gauge
end Critical.Shield.Method.Vary
