import Critical.TangentDuoCrudeLimit
import Critical.AnnulusFreeRareFall
import Critical.AnnulusFreeRareReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareTurnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareTurnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareTurnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N

omit [Nonempty Ω] in
theorem Patterns.transpose {d : Board s w N θ M} {hj : j < endIndex}
    {v v' : View (ord) N θ} {t : UnitTorus} {κ Y : ℝ}
    (h : d.Patterns hj v t g κ Y) (he : v'.old = v.old) :
    d.Patterns hj v' t g κ Y := by
  have hk : v'.kernel = v.kernel := by
    rcases v with ⟨_,_,a,_,_,_,_,_,_⟩
    rcases v' with ⟨_,_,a',_,_,_,_,_,_⟩
    change a' = a at he
    subst a'
    rfl
  obtain ⟨p,hp,hw,hy,hc,hm,S,hS,hμ,h₁,h₂⟩ := h
  refine ⟨p,hp,hw,hy,hc,hm,S,hS,hμ,?_,?_⟩
  · filter_upwards [h₁] with z hz
    intro hs
    obtain ⟨ha,hb⟩ := hz hs
    exact ⟨by simpa only [hk] using ha,by simpa only [hk] using hb⟩
  · simpa only [hk] using h₂

def OuterTests (hj : j < endIndex) (X : TangentV) (H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N θ (GreenSum.roomCost β)),
    letI := d.slice_pos hj
    let v := d.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus), d.GapTest hj X v t H ∧
      v.LongRange ((ν₀).restrict ((h₀).safe (level s N θ (j+1))))
        (fun z => d.readRoot hj.le X z + d.rowTest hj.le z (d.stepDirection hj X z t)) M H

theorem rare_turn
    {σ : ℝ} (hlarge : 4*N^260 ≤ Real.exp N) (hsig : 0 ≤ σ) (hwide : H ≤ N*σ)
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
    (htight : d.TightReports hj X H) (ho : d.OuterTests hj X H)
    (hpat : ∃ v : FreeSum.View (ord) N θ, v.old = (d.site hj.le).S ∧
      ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, d.Patterns hj v t g κ Y)
    (hcal : d.Calibrated hj.le) (x : PT) :
    eLpNorm (d.moved hj X x) 128 (d.pointLaw (j+1)) ≤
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
    (d.rare_clips hn d.fit.low he₁ hsig hwide hh hsmall hr hs hhi hv hD hratio)
  have htight₁ := d.tight_clips hn d.fit.low hlarge hsig hwide hh hsmall hr hs hhi hv hD hratio hj
  have hga := ha.trans (mul_le_mul_of_nonneg_left d.fit.high hg.le)
  obtain ⟨v,hv',hp'⟩ := hpat
  have htr : d.TrackRows X j g H := by
    intro hp hj'
    letI := d.slice_pos hj'
    filter_upwards [ho hp,hp'] with t h₀' ht'
    obtain ⟨κ,Y,hy⟩ := ht'
    exact ⟨⟨κ,Y,hy.transpose hv'.symm⟩,
      d.gap_budget hj t hfund.1 hr hs hhi hv hn hq hθ hlarge hrare hM hga hscale hord
        htight hD (htight₁ t) h₀'.1,h₀'.2⟩
  exact htr.moved_actual he hclip hreg hmv hr hs hn hh hv hq hw hg ha hu hD hfund h₁ hl
    hM ht hθ hp₀ hθ₀ hk hd₀ hσ hτ hhi hrare hj hnear hcal x

end Board
end Gauge
end Critical.Shield.Method.Vary
