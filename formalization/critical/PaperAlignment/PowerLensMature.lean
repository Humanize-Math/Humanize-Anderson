import PaperAlignment.PowerLensMove
import Critical.AnnulusFreeRareMature
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance newlensMatureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option Elab.async false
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




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance newlensMatureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance newlensMatureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance newlensMatureVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem lens_mature_move
    {σ T : ℝ} (hlarge : 4*N^260 ≤ Real.exp N) (hsig : 0 ≤ σ) (hwide : T ≤ N*σ)
    (hT : 0 ≤ T) (hDT : (load₀).D j X ≤ T)
    (hvT : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*T)
    (hhiT : d.Higher X 256 T (historyExponent m+52))
    (hratio : forward (r₀) w.2.1.2.1 X = 0 ∨ σ ≤ readingLimit A*‖forward (r₀) w.2.1.2.1 X‖)
    (hscale : RareVolume N) (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (he : d.Preserved)
    (hreg : Regime C N θ) (hmv : MovingProbes m)
    (hr : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ allowance N θ)
    (hg : 0 < g) (ha : 1 ≤ g*A) (hu : θ ≤ 1) (hD : (load₀).D j X ≤ H)
    (hfund : d.RowBudget ∧ Shot.transportStart β ≤ A ∧ Real.exp 100 ≤ N) (h₁ : Reading.report_bound.choose ≤ N) (hl : 100 ≤ Real.log N)
    (hM : 1 ≤ M) (ht : g ≤ 1) (hθ : θ ≤ 1/100000000)
    (hp₀ : SamplingBudget β N θ (c₁))
    (hθ₀ : 0 < θ) (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ allowance N θ)
    (hd₀ : ∀ hj : j < endIndex, g/4 ≤ |d.rowDen hj|) (hσ : normal256 ≤ N) (hτ : Turn.stop ≤ N)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hrare : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hj : j < endIndex) (hnear : d.NearReports hj X H)
    (htight : d.TightReports hj X H) (ho : d.FreshRows hj X H)
    (hr₁ : d.RemoteRoot hj X H) (hr₂ : d.RemoteStep hj X H)
    (hN₀ : 14688 ≤ N) (hbuffer : View.bufferConstant ≤ N)
    (hpat : ∃ v : FreeSum.View (ord) N θ, v.old = (d.site hj.le).S ∧
      ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, d.Patterns hj v t g κ Y)
    (hcal : d.Calibrated hj.le) (x : PT)
    {δ : ℝ} (hδ : 0 < δ) (huδ : δ ≤ 1) (hs₀ : 4 ≤ δ*N^θ) :
    eLpNorm (d.weightedShort hδ hj X x) 128 (d.pointLaw (j+1)) ≤
      ENNReal.ofReal (d.propagationCost X j g + reserve N H) := by
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=allowance N θ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [hθ] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  have he₁ : 4*N^3 ≤ Real.exp N :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.large (by decide : (3:ℕ) ≤ 260))
      (by norm_num : (0:ℝ) ≤ 4)).trans hlarge
  have hclip : d.AdmissibleClips X j H := Or.inr
    (d.rare_clips hn d.fit.low he₁ hsig hwide hT hsmall hr hs hhiT hvT hDT hratio)
  have htight₁ := d.tight_clips hn d.fit.low hlarge hsig hwide hT hsmall hr hs hhiT hvT hDT hratio hj
  have hga := ha.trans (mul_le_mul_of_nonneg_left d.fit.high hg.le)
  obtain ⟨v,hv',hp'⟩ := hpat
  have htr : d.PointRows X j g H := by
    intro hp hj'
    letI := d.slice_pos hj'
    have hw₁ : (ord:ℝ)*(d.exactView hj' hp).w ≤ 2*Real.exp 1*N^θ := by
      change (ord:ℝ)*rad (j+1) ≤ 2*Real.exp 1*N^θ
      rw [mul_comm,←div_inv_eq_mul,inv_order hj']
      exact (d.fit.ratio hj').2
    filter_upwards [d.capped_exterior hj' hp hN₀ hlarge hord hbuffer hh hθ hp₀ hw₁ hr₁ hr₂,
      hp'] with t hext ht'
    intro H₁ hm he
    obtain ⟨κ,Y,hy'⟩ := ht'
    have hy : d.Patterns hj' (d.exactView hj' hp) t g κ Y := hy'.transpose hv'.symm
    have hgap := d.gap_budget hj t hfund.1 hr hs hhi hv hn hq hθ hlarge hrare hM hga hscale hord
      htight hD (htight₁ t) (ho hp t)
    have hf := hfund.1
    have hold : (d.exactView hj' hp).old = (1/(ord:ℝ))^2 := by
      change (d.site hj'.le).S = _
      rw [d.site_time,one_div,inv_order hj']
    have hκ := hy.track hj' hold (d.cellProbe_apply hj' hp t) hf h₁ hq hu hl hg ht hM
    have ha' := hκ.pair hj' hf h₁ hq hu hg ha hn hl hh hD (d.genuine hr hs hj' hn hh hv hq hw t) hm he
    have hi := d.genuine hr hs hj' hn hh hv hq hw t
    have hc := hp₀.kernel.1 (d.slice_order hj')
    have he' := (d.exactView hj' hp).envelope_limit hn hθ hp₀.price hw₁
    have hn' := (d.exactView hj' hp).envelope_nn
    have hg₁ := hy.traces hj' (d.cellProbe_apply hj' hp t) hf h₁ hq hu hg hM
    have hpaid := hg₁.paid hj' hq hu hl hg ht hc hk (hd₀ hj') hi
      hm he hv hh hD ha hn hθ₀ hσ hτ (scaled_fee hn hh hn' he') ((h₀).safe (level s N θ (j+1)))
    have hfields := d.point_fields hj' hp hreg hmv hn hh hM hθ hq hc.large hf hr hhi hv hrare
      hnear ((d.exactView hj' hp).envelope_small hn hθ hp₀.price hw₁) t
    have ht₀ := hy.localize hj' hold hf h₁ hq hu hl hg ht hM hc hk (hd₀ hj') hi
      hm he hv hh hD ha hn hθ₀ hσ hτ (half_fee hn hh hn' he') _ hfields
    have htotal (i : C₁) : FreeSum.Bill ((ν₀).restrict ((h₀).safe (level s N θ (j+1)))) (fun z =>
        (d.exactView hj' hp).cellMean (M*Real.log N) t (d.rowTest hj'.le z (d.stepDirection hj' X z t)) i -
        d.cellScreen hj' t H₁ ((c₁)*Real.log N/(ord:ℝ)) (localCap N θ/8*g) i z (d.stepDirection hj' X z t))
        (((reserve N H/2)/(2+4*(d.exactView hj' hp).envelope))/8) := by
      simp only [←d.cellProbe_apply hj' hp t]
      exact hpaid i
    exact ⟨ha'.1,ha'.2,hgap.test (fun R => (OffBall.rawInfo W R).le),
      ht₀,htotal,hext⟩
  exact htr.short_actual he hclip hreg hmv hr hs hn hh hv hq hw hg hD hfund hM hθ hp₀
    hθ₀ hk hd₀ hhi hrare hj hnear hcal x hδ huδ hs₀

end Board
end Gauge
end Critical.Shield.Method.Vary


end
